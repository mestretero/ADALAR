//! Hızlı erişim: son kullanılanlar, diskler ve sabit klasörler; Dosya Gezgini açmadan içlerinde gezilir.
//! Yalnız okur; hiçbir dosyaya dokunmaz.
use crate::find::{age, edit, midnight, short, size_text, type_icon};
use crate::gfx::*;
use crate::index;
use crate::motion::Spring;
use crate::shell;
use crate::start::fold;
use crate::theme::*;
use crate::views::*;
use std::collections::HashMap;
use std::fs::Metadata;
use std::os::windows::fs::MetadataExt;
use std::sync::mpsc::{channel, Sender};
use std::sync::Mutex;
use std::time::{Duration, Instant, UNIX_EPOCH};
use windows::core::*;
use windows::Win32::Foundation::*;
use windows::Win32::Graphics::Direct2D::Common::D2D_RECT_F;
use windows::Win32::Graphics::Direct2D::ID2D1Bitmap;
use windows::Win32::Storage::FileSystem::*;
use windows::Win32::System::Com::*;
use windows::Win32::UI::Input::KeyboardAndMouse::*;
use windows::Win32::UI::Shell::*;
use windows::Win32::UI::WindowsAndMessaging::PostMessageW;

const WIDTH: f32 = 880.0;
const INPUT: f32 = 58.0;
const SIDE: f32 = 216.0; // sol sütunun sağ kenarı
const PATH: f32 = 36.0; // yol satırı
const TOP: f32 = INPUT + PATH + 2.0;
const VIEW: f32 = 480.0;
const FOOT: f32 = 32.0;
const ROW: f32 = 44.0;
const HEAD: f32 = 28.0;
const TOOL: f32 = 34.0;
const PINS: usize = 6;
const MOST: usize = 4000;

#[derive(Clone, PartialEq)]
struct Entry {
    path: String,
    name: String,
    folded: String,
    folder: bool,
    size: u32, // KB
    time: u32,
}

impl Entry {
    fn new(path: String, m: &Metadata, time: Option<u32>) -> Entry {
        let name = path.trim_end_matches('\\').rsplit('\\').next().unwrap_or("").to_string();
        let changed = m.modified().ok().and_then(|t| t.duration_since(UNIX_EPOCH).ok()).map_or(0, |t| t.as_secs() as u32);
        Entry { folded: fold(&name), name, folder: m.is_dir(), size: (m.len() / 1024).clamp(1, u32::MAX as u64) as u32, time: time.unwrap_or(changed), path }
    }
}

#[derive(Clone, PartialEq)]
struct Drive {
    root: String,
    name: String,
    full: f32,
    free: String,
}

enum Job {
    Home(Vec<String>),
    Folder(String),
    Search(u64, String, Option<String>),
}

enum News {
    Drives(Vec<Drive>),
    Home(Vec<Entry>, Vec<Entry>),
    Folder(String, Option<Vec<Entry>>),
    Search(u64, Vec<Entry>, Vec<Entry>),
}

static NEWS: Mutex<Vec<News>> = Mutex::new(Vec::new());

fn drives() -> Vec<Drive> {
    let mask = unsafe { GetLogicalDrives() };
    (0..26u8)
        .filter(|n| mask & 1 << n != 0)
        .filter_map(|n| unsafe {
            let letter = (b'A' + n) as char;
            let root = format!("{letter}:\\");
            let wide = HSTRING::from(root.as_str());
            if !matches!(GetDriveTypeW(&wide), 2 | 3) {
                return None; // yalnız sabit ve takılıp çıkan diskler; ağ bekletmesin
            }
            let (mut free, mut all) = (0u64, 0u64);
            GetDiskFreeSpaceExW(&wide, None, Some(&mut all), Some(&mut free)).ok()?;
            let mut label = [0u16; 64];
            let _ = GetVolumeInformationW(&wide, Some(&mut label), None, None, None, None);
            let label = String::from_utf16_lossy(&label[..label.iter().position(|c| *c == 0).unwrap_or(0)]);
            let name = if label.is_empty() { format!("{letter}:") } else { format!("{letter}:  {label}") };
            Some(Drive { root, name, full: 1.0 - free as f32 / all.max(1) as f32, free: format!("{} GB boş", free >> 30) })
        })
        .collect()
}

/// Okunmuş kısayollar: yol -> (zaman, hedef)
type Known = HashMap<std::path::PathBuf, (u32, Option<String>)>;

/// Windows'un "son kullanılanlar" kısayolları, yeniden eskiye.
fn recent(pins: &[String], known: &mut Known) -> (Vec<Entry>, Vec<Entry>) {
    let (mut folders, mut files): (Vec<Entry>, Vec<Entry>) = (vec![], vec![]);
    let place = std::env::var("APPDATA").unwrap_or_default() + "\\Microsoft\\Windows\\Recent";
    let mut links: Vec<_> = std::fs::read_dir(place)
        .into_iter()
        .flatten()
        .flatten()
        .filter(|e| e.path().extension().is_some_and(|x| x == "lnk"))
        .filter_map(|e| Some((e.metadata().ok()?.modified().ok()?.duration_since(UNIX_EPOCH).ok()?.as_secs() as u32, e.path())))
        .collect();
    links.sort_by_key(|l| std::cmp::Reverse(l.0));
    let add = |list: &mut Vec<Entry>, path: String, time: u32, most: usize| {
        if list.len() < most && !list.iter().any(|e| e.path.eq_ignore_ascii_case(&path)) {
            if let Ok(m) = std::fs::metadata(&path) {
                list.push(Entry::new(path, &m, Some(time)));
            }
        }
    };
    for (time, link) in links.into_iter().take(160) {
        let old = known.get(&link).filter(|k| k.0 == time).map(|k| k.1.clone());
        let path = old.unwrap_or_else(|| {
            let fresh = target(&link.to_string_lossy()).filter(|p| p.contains(":\\"));
            known.insert(link, (time, fresh.clone()));
            fresh
        });
        let Some(path) = path else { continue };
        let Ok(m) = std::fs::metadata(&path) else { continue };
        if !m.is_dir() {
            add(&mut files, path.clone(), time, 24);
        }
        // Projenin derinindeki dosya değil, projenin kendisi işe yarar
        let folder = if m.is_dir() { Some(path.as_str()) } else { path.rsplit_once('\\').map(|p| p.0) };
        if let Some(f) = folder.filter(|f| f.len() > 3) {
            add(&mut folders, under(f, pins), time, 8);
        }
    }
    (folders, files)
}

/// Sabit klasörün içindeyse onun hemen altındaki klasör; değilse kendisi.
fn under(folder: &str, pins: &[String]) -> String {
    for p in pins {
        let p = p.trim_end_matches('\\');
        let inside = folder.get(..p.len()).is_some_and(|s| s.eq_ignore_ascii_case(p));
        if let Some(rest) = folder.get(p.len()..).filter(|r| inside && r.starts_with('\\')) {
            let end = rest[1..].find('\\').map_or(folder.len(), |i| p.len() + 1 + i);
            return folder[..end].into();
        }
    }
    folder.into()
}

/// Kısayolun gösterdiği yerel yol, dosyanın kendisinden okunur (MS-SHLLINK biçimi).
/// Kabuğa sorulmaz: internet kısayolu okurken kabuk açılışta eski Internet Explorer kütüphanelerini (mshtml, urlmon) yüklüyordu.
fn target(link: &str) -> Option<String> {
    link_path(&std::fs::read(link).ok()?)
}

fn link_path(b: &[u8]) -> Option<String> {
    let u16_at = |at: usize| Some(u16::from_le_bytes(b.get(at..at + 2)?.try_into().ok()?) as usize);
    let u32_at = |at: usize| Some(u32::from_le_bytes(b.get(at..at + 4)?.try_into().ok()?) as usize);
    if u32_at(0)? != 0x4C {
        return None; // kısayol değil
    }
    let flags = u32_at(0x14)?;
    let mut at = 0x4C;
    if flags & 0x1 != 0 {
        at += 2 + u16_at(at)?; // hedefin kabuk kimliği; atlanır
    }
    if flags & 0x2 == 0 {
        return None; // yerel yol yok (internet adresi, özel klasör)
    }
    let info = b.get(at..at + u32_at(at)?)?;
    let field = |n: usize| Some(u32::from_le_bytes(info.get(n..n + 4)?.try_into().ok()?) as usize);
    if field(8)? & 0x1 == 0 {
        return None; // ağ yolu
    }
    let wide = |from: usize| {
        let units: Vec<u16> = info.get(from..)?.chunks_exact(2).map(|c| u16::from_le_bytes([c[0], c[1]])).take_while(|c| *c != 0).collect();
        Some(String::from_utf16_lossy(&units))
    };
    let narrow = |from: usize| ansi(info.get(from..)?.split(|c| *c == 0).next()?);
    // Yeni kısayollarda yolun Unicode yazılışı da var
    let (base, suffix) = if field(4)? >= 0x24 { (wide(field(0x1C)?)?, wide(field(0x20)?)?) } else { (narrow(field(0x10)?)?, narrow(field(0x18)?)?) };
    let path = if suffix.is_empty() { base } else { format!("{}\\{suffix}", base.trim_end_matches('\\')) };
    path.contains(":\\").then_some(path)
}

/// Sistemin kod sayfasıyla yazılmış yol (Türkçe Windows'ta 1254).
fn ansi(bytes: &[u8]) -> Option<String> {
    if bytes.is_ascii() {
        return Some(String::from_utf8_lossy(bytes).into());
    }
    use windows::Win32::Globalization::{MultiByteToWideChar, CP_ACP, MULTI_BYTE_TO_WIDE_CHAR_FLAGS};
    let mut out = vec![0u16; bytes.len()];
    let n = unsafe { MultiByteToWideChar(CP_ACP, MULTI_BYTE_TO_WIDE_CHAR_FLAGS(0), bytes, Some(&mut out)) };
    (n > 0).then(|| String::from_utf16_lossy(&out[..n as usize]))
}

#[cfg(test)]
fn shell_target(link: &str) -> Option<String> {
    unsafe {
        let l: IShellLinkW = CoCreateInstance(&ShellLink, None, CLSCTX_INPROC_SERVER).ok()?;
        l.cast::<IPersistFile>().ok()?.Load(&HSTRING::from(link), STGM_READ).ok()?;
        let mut path = [0u16; 1024];
        l.GetPath(&mut path, std::ptr::null_mut(), 0).ok()?;
        let end = path.iter().position(|c| *c == 0)?;
        (end > 0).then(|| String::from_utf16_lossy(&path[..end]))
    }
}

fn list(folder: &str) -> Option<Vec<Entry>> {
    const HIDDEN: u32 = FILE_ATTRIBUTE_HIDDEN.0 | FILE_ATTRIBUTE_SYSTEM.0;
    let all = std::fs::read_dir(folder).ok()?.flatten().take(MOST);
    Some(all.filter_map(|e| Some((e.path(), e.metadata().ok()?))).filter(|(_, m)| m.file_attributes() & HIDDEN == 0).map(|(p, m)| Entry::new(p.to_string_lossy().into(), &m, None)).collect())
}

fn known(id: &GUID) -> Option<String> {
    unsafe {
        let p = SHGetKnownFolderPath(id, KF_FLAG_DEFAULT, None).ok()?;
        let s = p.to_string().ok();
        CoTaskMemFree(Some(p.0 as _));
        s
    }
}

fn parent(folder: &str) -> Option<String> {
    let f = folder.trim_end_matches('\\');
    let up = f.rsplit_once('\\')?.0;
    Some(if up.len() == 2 { format!("{up}\\") } else { up.into() })
}

enum Row {
    Head(&'static str),
    Window(HWND, String),
    File(Entry),
}

impl Row {
    fn height(&self) -> f32 {
        if matches!(self, Row::Head(_)) { HEAD } else { ROW }
    }
    fn key(&self) -> Option<String> {
        match self {
            Row::Head(_) => None,
            Row::Window(h, _) => Some(format!("\u{1}{}", h.0 as isize)),
            Row::File(e) => Some(e.path.clone()),
        }
    }
}

#[derive(PartialEq, Clone, Copy)]
enum Over {
    Explorer,
    Back,
    Sort,
    Crumb(usize),
    Side(usize),
    Row(usize),
    Tool(usize, usize), // satır, düğme
}

struct Side {
    r: D2D_RECT_F,
    kind: SideKind,
}

enum SideKind {
    Home,
    Head(&'static str),
    Drive(Drive),
    Place(&'static str, String, String), // simge, ad, yol
}

impl SideKind {
    fn path(&self) -> Option<&str> {
        match self {
            SideKind::Drive(d) => Some(&d.root),
            SideKind::Place(_, _, p) => Some(p),
            _ => None,
        }
    }
}

pub struct Places {
    pub windows: Vec<(HWND, String)>, // açık Dosya Gezgini pencereleri
    folder: Option<String>,           // None: son kullanılanlar
    past: Vec<Option<String>>,
    query: String,
    drives: Vec<Drive>,
    known: Vec<(&'static str, &'static str, String)>,
    pins: Vec<String>,
    folders: Vec<Entry>,
    files: Vec<Entry>,
    items: Option<Vec<Entry>>, // açık klasörün içi; None: açılamadı
    ready: bool,
    asked: Option<Instant>, // cevabı beklenen ya da son yenileme
    waiting: bool,
    found: (Vec<Entry>, Vec<Entry>), // bu klasörde, her yerde
    turn: u64,
    by_name: bool,
    rows: Vec<Row>,
    chosen: String,
    by_hand: bool,
    hover: Option<Over>,
    glow: Spring,
    scroll: Spring,
    at: (f32, f32),
    press: Option<(f32, f32)>,
    last: Option<(Instant, String)>,
    icons: HashMap<String, Option<ID2D1Bitmap>>,
    pub code: Option<String>, // VS Code
    jobs: Sender<Job>,
    wants: Option<(Vec<String>, String)>, // önizlenecek dosyalar ve seçili olan
}

const PLACES: PCWSTR = w!("Yerler");

impl Places {
    pub fn new(target: HWND, message: u32) -> Places {
        let (jobs, inbox) = channel::<Job>();
        let target = target.0 as isize;
        let _ = std::thread::Builder::new().stack_size(512 * 1024).spawn(move || {
            unsafe {
                let _ = CoInitializeEx(None, COINIT_APARTMENTTHREADED);
            }
            let send = |news: News| {
                NEWS.lock().unwrap().push(news);
                unsafe {
                    let _ = PostMessageW(Some(HWND(target as _)), message, WPARAM(0), LPARAM(0));
                }
            };
            let mut known = Known::new();
            while let Ok(job) = inbox.recv() {
                let mut all: Vec<Job> = std::iter::once(job).chain(inbox.try_iter()).collect();
                // Hızlı yazınca yalnız son arama
                let last = all.iter().rposition(|j| matches!(j, Job::Search(..)));
                let mut n = 0;
                all.retain(|j| {
                    n += 1;
                    !matches!(j, Job::Search(..)) || Some(n - 1) == last
                });
                for job in all {
                    let news = match job {
                        Job::Home(pins) => {
                            send(News::Drives(drives())); // liste diskleri bekletmesin
                            let (folders, files) = recent(&pins, &mut known);
                            News::Home(folders, files)
                        }
                        Job::Folder(f) => {
                            let items = list(&f);
                            News::Folder(f, items)
                        }
                        Job::Search(turn, text, here) => {
                            let a = index::search(&text, 0, here.as_deref(), midnight());
                            let turn_in = |h: Vec<index::Hit>| {
                                h.into_iter()
                                    .map(|h| {
                                        let name = h.path.rsplit('\\').next().unwrap_or("").to_string();
                                        Entry { folded: String::new(), name, folder: h.folder, size: h.size, time: h.time, path: h.path }
                                    })
                                    .collect()
                            };
                            News::Search(turn, turn_in(a.here), turn_in(a.all))
                        }
                    };
                    send(news);
                }
            }
        });
        let places = [
            ("\u{E8FC}", "Masaüstü", known(&FOLDERID_Desktop)),
            ("\u{E8A5}", "Belgeler", known(&FOLDERID_Documents)),
            ("\u{E896}", "İndirilenler", known(&FOLDERID_Downloads)),
            ("\u{E91B}", "Resimler", known(&FOLDERID_Pictures)),
            ("\u{E714}", "Videolar", known(&FOLDERID_Videos)),
        ];
        let var = |n: &str| std::env::var(n).unwrap_or_default();
        let code = [var("LOCALAPPDATA") + "\\Programs\\Microsoft VS Code\\Code.exe", var("ProgramFiles") + "\\Microsoft VS Code\\Code.exe"];
        let mut fresh = Places {
            windows: vec![],
            folder: None,
            past: vec![],
            query: String::new(),
            drives: vec![],
            known: places.into_iter().filter_map(|(g, n, p)| Some((g, n, p?))).collect(),
            pins: shell::read_setting(shell::SETTINGS, PLACES).unwrap_or_default().lines().filter(|l| !l.is_empty()).map(String::from).collect(),
            folders: vec![],
            files: vec![],
            items: Some(vec![]),
            ready: false,
            asked: None,
            waiting: false,
            found: (vec![], vec![]),
            turn: 0,
            by_name: false,
            rows: vec![],
            chosen: String::new(),
            by_hand: false,
            hover: None,
            glow: Spring::new(0.0, 500.0, 0.0),
            scroll: Spring::new(0.0, 340.0, 0.0),
            at: (0.0, 0.0),
            press: None,
            last: None,
            icons: HashMap::new(),
            code: code.into_iter().find(|p| std::path::Path::new(p).exists()),
            jobs,
            wants: None,
        };
        fresh.refresh(); // ilk açılışta beklenmesin
        fresh
    }

    pub fn open(&mut self) {
        (self.hover, self.press, self.last) = (None, None, None);
        self.past.clear();
        self.folder = None;
        self.query.clear();
        self.refresh();
        self.changed();
    }

    /// Açıkken arada bir: klasör değiştiyse görünsün. Cevap gelmeden yenisi istenmez.
    pub fn renew(&mut self) {
        if !self.waiting && self.asked.is_none_or(|t| t.elapsed() > Duration::from_secs(4)) {
            self.refresh();
        }
    }

    fn refresh(&mut self) {
        (self.asked, self.waiting) = (Some(Instant::now()), true);
        let _ = self.jobs.send(match &self.folder {
            Some(f) => Job::Folder(f.clone()),
            None => Job::Home(self.pins.clone()),
        });
    }

    pub fn receive(&mut self) {
        for news in std::mem::take(&mut *NEWS.lock().unwrap()) {
            match news {
                News::Drives(drives) => self.drives = drives,
                News::Home(folders, files) => {
                    (self.folders, self.files) = (folders, files);
                    self.waiting &= self.folder.is_some();
                    self.ready |= self.folder.is_none();
                }
                News::Folder(f, items) if self.folder.as_ref() == Some(&f) => (self.items, self.ready, self.waiting) = (items, true, false),
                News::Search(turn, here, all) if turn == self.turn => self.found = (here, all),
                _ => continue,
            }
            self.arrange();
        }
    }

    pub fn let_go(&mut self) {
        self.press = None;
    }

    fn go(&mut self, to: Option<String>) {
        if to != self.folder {
            self.past.push(self.folder.take());
            self.enter(to, String::new());
        } else if !self.query.is_empty() {
            self.query.clear();
            self.changed();
        }
    }

    /// `mark`: girince seçili olacak satır.
    fn enter(&mut self, to: Option<String>, mark: String) {
        self.folder = to;
        self.query.clear();
        (self.items, self.ready, self.last) = (Some(vec![]), self.folder.is_none(), None);
        self.refresh();
        self.changed();
        if !mark.is_empty() {
            (self.chosen, self.by_hand) = (mark, true);
        }
    }

    fn back(&mut self) {
        let from = self.folder.clone().unwrap_or_default();
        if let Some(to) = self.past.pop() {
            self.enter(to, from);
        }
    }

    fn up(&mut self) {
        if let Some(f) = self.folder.clone() {
            self.past.push(Some(f.clone()));
            self.enter(parent(&f), f);
        }
    }

    fn changed(&mut self) {
        self.turn += 1;
        self.found = (vec![], vec![]);
        self.by_hand = false;
        self.scroll.jump(0.0);
        if !self.query.trim().is_empty() {
            let _ = self.jobs.send(Job::Search(self.turn, self.query.clone(), self.folder.clone()));
        }
        self.arrange();
    }

    fn arrange(&mut self) {
        let words: Vec<String> = fold(&self.query).split_whitespace().map(String::from).collect();
        let fits = |e: &&Entry| words.iter().all(|w| e.folded.contains(w.as_str()));
        let mut rows: Vec<Row> = vec![];
        let mut group = |name: &'static str, all: Vec<Entry>| {
            let seen: Vec<String> = rows.iter().filter_map(Row::key).map(|k| k.to_lowercase()).collect();
            let all: Vec<Entry> = all.into_iter().filter(|e| !seen.contains(&e.path.to_lowercase())).collect();
            if !all.is_empty() {
                if !name.is_empty() {
                    rows.push(Row::Head(name));
                }
                rows.extend(all.into_iter().map(Row::File));
            }
        };
        if self.folder.is_some() {
            let mut all: Vec<Entry> = self.items.iter().flatten().filter(fits).cloned().collect();
            if self.by_name {
                all.sort_by(|a, b| (!a.folder, &a.folded).cmp(&(!b.folder, &b.folded)));
            } else {
                all.sort_by_key(|e| (!e.folder, std::cmp::Reverse(e.time)));
            }
            group("", all);
            group("Alt klasörlerde", self.found.0.clone());
        } else {
            group("Son klasörler", self.folders.iter().filter(fits).cloned().collect());
            if words.is_empty() {
                group("Son dosyalar", self.files.clone());
            } else {
                // Aranan çoğu zaman bir klasördür (proje): onlar üstte
                let (folders, files): (Vec<Entry>, Vec<Entry>) = self.found.1.iter().cloned().partition(|e| e.folder);
                group("Klasörler", folders.into_iter().take(12).collect());
                group("Son dosyalar", self.files.iter().filter(fits).cloned().collect());
                group("Dosyalar", files);
            }
        }
        if self.folder.is_some() && !words.is_empty() {
            group("Her yerde", self.found.1.clone());
        }
        if self.folder.is_none() && words.is_empty() && !self.windows.is_empty() {
            let open = self.windows.iter().map(|(h, t)| Row::Window(*h, t.clone()));
            rows.splice(0..0, std::iter::once(Row::Head("Açık pencereler")).chain(open));
        }
        self.rows = rows;
        if !self.by_hand || self.place().is_none() {
            // İlk seçili satır pencere değil klasör olsun
            let first = self.rows.iter().find(|r| matches!(r, Row::File(_))).or(self.rows.iter().find(|r| r.key().is_some()));
            self.chosen = first.and_then(Row::key).unwrap_or_default();
        }
        self.scroll.to = self.scroll.to.min(self.limit());
        if matches!(self.hover, Some(Over::Row(_) | Over::Tool(..))) {
            self.hover = self.over(self.at.0, self.at.1);
        }
    }

    fn place(&self) -> Option<usize> {
        self.rows.iter().position(|r| r.key().is_some_and(|k| k == self.chosen))
    }

    fn height(&self) -> f32 {
        self.rows.iter().map(Row::height).sum()
    }

    fn limit(&self) -> f32 {
        (self.height() - VIEW).max(0.0)
    }

    // ---- İşler ----

    fn run(&mut self, i: usize) -> Option<Act> {
        match self.rows.get(i)? {
            Row::Head(_) => None,
            Row::Window(h, _) => Some(Act::Focus(*h)),
            Row::File(e) if e.folder => {
                let path = e.path.clone();
                self.go(Some(path));
                None
            }
            Row::File(e) => Some(Act::OpenFile(e.path.clone())),
        }
    }

    /// Klasörü Dosya Gezgini'nde açar, dosyayı orada gösterir.
    fn show(&self, i: usize) -> Option<Act> {
        match self.rows.get(i)? {
            Row::File(e) if e.folder => Some(Act::Explorer(e.path.clone())),
            Row::File(e) => Some(Act::Locate(e.path.clone())),
            Row::Window(h, _) => Some(Act::Focus(*h)),
            Row::Head(_) => None,
        }
    }

    fn pin(&mut self, path: &str) {
        if self.pins.iter().any(|p| p == path) {
            self.pins.retain(|p| p != path);
        } else {
            self.pins.truncate(PINS - 1);
            self.pins.insert(0, path.into());
        }
        shell::write_setting(shell::SETTINGS, PLACES, &self.pins.join("\n"));
    }

    /// Satırın sağındaki düğmeler.
    fn tools(&self, r: &Row) -> Vec<(&'static str, &'static str)> {
        match r {
            Row::File(e) if e.folder => {
                let kept = self.pins.contains(&e.path);
                let mut all = vec![if kept { ("\u{E77A}", "Sabitten kaldır") } else { ("\u{E718}", "Sola sabitle") }];
                if self.code.is_some() {
                    all.push(("\u{E943}", "VS Code'da aç"));
                }
                all.push(("\u{E8A7}", "Dosya Gezgini'nde aç"));
                all
            }
            Row::File(_) => vec![("\u{E838}", "Klasöründe göster")],
            _ => vec![],
        }
    }

    fn use_tool(&mut self, i: usize, n: usize) -> Option<Act> {
        let row = self.rows.get(i)?;
        let count = self.tools(row).len();
        let Row::File(e) = row else { return None };
        let path = e.path.clone();
        match n {
            _ if n + 1 == count => self.show(i),
            0 => {
                self.pin(&path);
                None
            }
            _ => Some(Act::Code(path)),
        }
    }

    /// Boşluk'a basıldıysa: listedeki dosyalar ve seçili olan.
    pub fn wants(&mut self) -> Option<(Vec<String>, String)> {
        self.wants.take()
    }

    fn preview(&mut self) -> bool {
        let Some(Row::File(e)) = self.place().map(|i| &self.rows[i]) else { return false };
        if e.folder {
            return false;
        }
        let chosen = e.path.clone();
        let files = self.rows.iter().filter_map(|r| match r {
            Row::File(e) if !e.folder => Some(e.path.clone()),
            _ => None,
        });
        self.wants = Some((files.collect(), chosen));
        true
    }

    pub fn typed(&mut self, c: char) {
        // Arama boşken ya da ok / tıkla bir dosya seçilmişken Boşluk aramaya yazılmaz, gösterir
        if c == ' ' && (self.query.is_empty() || self.by_hand) && (self.preview() || self.query.is_empty()) {
            return;
        }
        if c == '\u{8}' && self.query.is_empty() {
            return self.up();
        }
        if edit(&mut self.query, c) {
            self.changed();
        }
    }

    pub fn key(&mut self, k: VIRTUAL_KEY) -> Option<Act> {
        let held = |k: VIRTUAL_KEY| unsafe { GetAsyncKeyState(k.0 as i32) } < 0;
        match k {
            VK_RETURN => {
                let i = self.place()?;
                if held(VK_CONTROL) {
                    return self.show(i);
                }
                if let (true, Some(_), Row::File(e)) = (held(VK_SHIFT), &self.code, &self.rows[i]) {
                    return Some(Act::Code(e.path.clone()));
                }
                return self.run(i);
            }
            VK_LEFT if self.query.is_empty() => self.up(),
            VK_RIGHT if self.query.is_empty() => {
                let i = self.place()?;
                if matches!(&self.rows[i], Row::File(e) if e.folder) {
                    return self.run(i);
                }
            }
            VK_DOWN | VK_UP | VK_NEXT | VK_PRIOR => {
                let live: Vec<usize> = (0..self.rows.len()).filter(|i| self.rows[*i].key().is_some()).collect();
                let now = self.place().and_then(|p| live.iter().position(|i| *i == p)).unwrap_or(0);
                let to = match k {
                    VK_DOWN => now + 1,
                    VK_UP => now.saturating_sub(1),
                    VK_NEXT => now + 9,
                    _ => now.saturating_sub(9),
                };
                let i = *live.get(to.min(live.len().saturating_sub(1)))?;
                (self.chosen, self.by_hand) = (self.rows[i].key()?, true);
                let top: f32 = self.rows[..i].iter().map(Row::height).sum();
                let low = (top + ROW - VIEW).max(0.0);
                self.scroll.to = self.scroll.to.clamp(low, (top - HEAD).max(low)).min(self.limit());
            }
            _ => {}
        }
        None
    }

    // ---- Yerler ----

    fn side(&self) -> Vec<Side> {
        let mut out = vec![];
        let mut y = INPUT + 4.0;
        let mut add = |h: f32, kind: SideKind| {
            if y + h <= TOP + VIEW {
                out.push(Side { r: rect(12.0, y, SIDE - 20.0, h), kind });
                y += h;
            }
        };
        add(34.0, SideKind::Home);
        add(26.0, SideKind::Head("Diskler"));
        self.drives.iter().for_each(|d| add(46.0, SideKind::Drive(d.clone())));
        if !self.pins.is_empty() {
            add(26.0, SideKind::Head("Sabitlediklerin"));
        }
        for p in &self.pins {
            let name = p.trim_end_matches('\\').rsplit('\\').next().unwrap_or(p);
            add(32.0, SideKind::Place("\u{E718}", name.into(), p.clone()));
        }
        add(26.0, SideKind::Head("Klasörler"));
        self.known.iter().for_each(|(g, n, p)| add(32.0, SideKind::Place(g, n.to_string(), p.clone())));
        out
    }

    fn explorer_button(&self) -> D2D_RECT_F {
        rect(WIDTH - 158.0, 14.0, 142.0, 30.0)
    }

    fn sort_button(&self) -> D2D_RECT_F {
        rect(WIDTH - 126.0, INPUT + 4.0, 110.0, 27.0)
    }

    /// Yolun tıklanabilir parçaları: ad, gideceği yer.
    fn crumbs(&self) -> Vec<(String, String)> {
        let Some(f) = &self.folder else { return vec![] };
        let parts: Vec<&str> = f.trim_end_matches('\\').split('\\').collect();
        (0..parts.len()).map(|n| (parts[n].to_string(), if n == 0 { format!("{}\\", parts[0]) } else { parts[..=n].join("\\") })).collect()
    }

    /// Sığmayan yolun başı atılır.
    fn crumb_rects(&self) -> Vec<(usize, D2D_RECT_F)> {
        let all = self.crumbs();
        let width = |s: &str| (s.chars().count() as f32 * 7.4 + 18.0).min(190.0);
        let room = WIDTH - 140.0 - (SIDE + 44.0);
        let (mut from, mut sum) = (all.len(), 0.0);
        while from > 0 && sum + width(&all[from - 1].0) + 14.0 <= room {
            from -= 1;
            sum += width(&all[from].0) + 14.0;
        }
        let mut x = SIDE + 44.0;
        (from..all.len())
            .map(|n| {
                let w = width(&all[n].0);
                x += w + 14.0;
                (n, rect(x - w - 14.0, INPUT + 4.0, w, 27.0))
            })
            .collect()
    }

    fn over(&self, x: f32, y: f32) -> Option<Over> {
        let within = |r: &D2D_RECT_F| x >= r.left && x < r.right && y >= r.top && y < r.bottom;
        if within(&self.explorer_button()) {
            return Some(Over::Explorer);
        }
        if x < SIDE {
            return self.side().iter().position(|s| within(&s.r) && !matches!(s.kind, SideKind::Head(_))).map(Over::Side);
        }
        if y < TOP {
            if !self.past.is_empty() && within(&rect(SIDE + 6.0, INPUT + 4.0, 32.0, 27.0)) {
                return Some(Over::Back);
            }
            if self.folder.is_some() && within(&self.sort_button()) {
                return Some(Over::Sort);
            }
            return self.crumb_rects().into_iter().find(|c| within(&c.1)).map(|c| Over::Crumb(c.0));
        }
        if y >= TOP + VIEW || x >= WIDTH - 8.0 {
            return None;
        }
        let mut top = TOP - self.scroll.x;
        for (i, r) in self.rows.iter().enumerate() {
            top += r.height();
            if y < top {
                r.key()?;
                let count = self.tools(r).len();
                let from = WIDTH - 20.0 - count as f32 * TOOL;
                if x >= from && x < WIDTH - 20.0 {
                    return Some(Over::Tool(i, ((x - from) / TOOL) as usize));
                }
                return Some(Over::Row(i));
            }
        }
        None
    }
}

impl View for Places {
    fn size(&self) -> (f32, f32) {
        (WIDTH, TOP + VIEW + FOOT)
    }

    fn moved(&mut self, x: f32, y: f32) -> bool {
        self.at = (x, y);
        let now = self.over(x, y);
        if now == self.hover || self.press.is_some() {
            return false;
        }
        self.hover = now;
        self.glow.jump(0.0);
        self.glow.to = 1.0;
        true
    }

    fn left(&mut self) -> bool {
        self.press.is_none() && self.hover.take().is_some()
    }

    fn step(&mut self, dt: f32) -> bool {
        self.glow.step(dt);
        self.scroll.step(dt);
        self.glow.moving() || self.scroll.moving()
    }

    fn wheel(&mut self, notches: f32) -> bool {
        self.scroll.to = (self.scroll.to - notches * ROW * 2.0).clamp(0.0, self.limit());
        true
    }

    fn down(&mut self, x: f32, y: f32) -> Option<Act> {
        self.at = (x, y);
        self.hover = self.over(x, y);
        self.press = self.hover.map(|_| (x, y));
        None
    }

    fn drag(&mut self, _: f32) -> Option<Act> {
        let (x, y) = self.press?;
        if (self.at.0 - x).hypot(self.at.1 - y) < 6.0 {
            return None;
        }
        let Some(Over::Row(i)) = self.hover else { return None };
        let Row::File(e) = self.rows.get(i)? else { return None };
        self.press = None;
        Some(Act::Pull(e.path.clone()))
    }

    fn click(&mut self, x: f32, y: f32) -> Option<Act> {
        self.press.take()?; // sürüklemenin sonundaki bırakış tıklama değil
        match self.over(x, y)? {
            Over::Explorer => Some(Act::Explorer(self.folder.clone().unwrap_or_default())),
            Over::Back => {
                self.back();
                None
            }
            Over::Sort => {
                self.by_name = !self.by_name;
                self.changed();
                None
            }
            Over::Crumb(n) => {
                let to = self.crumbs().into_iter().nth(n)?.1;
                self.go(Some(to));
                None
            }
            Over::Side(n) => {
                let to = self.side().get(n)?.kind.path().map(String::from);
                self.go(to);
                None
            }
            Over::Tool(i, n) => {
                (self.chosen, self.by_hand) = (self.rows.get(i)?.key()?, true);
                self.use_tool(i, n)
            }
            Over::Row(i) => {
                (self.chosen, self.by_hand) = (self.rows.get(i)?.key()?, true);
                let twice = self.last.take().is_some_and(|(t, p)| p == self.chosen && t.elapsed() < Duration::from_millis(500));
                if twice || matches!(self.rows[i], Row::Window(..)) {
                    return self.run(i);
                }
                self.last = Some((Instant::now(), self.chosen.clone()));
                None
            }
        }
    }

    fn right(&mut self, x: f32, y: f32) -> Option<Act> {
        match self.over(x, y)? {
            Over::Row(i) | Over::Tool(i, _) => self.show(i),
            Over::Side(n) => self.side().get(n)?.kind.path().map(|p| Act::Explorer(p.into())),
            _ => None,
        }
    }

    fn paint(&mut self, g: &Gfx) {
        let p = pal();
        let (w, h) = self.size();
        let (glow, hover) = (self.glow.x, self.hover);
        let lit = |o: Over| if hover == Some(o) { glow } else { 0.0 };
        g.panel(rect(0.0, 0.0, w, h), 22.0);

        // Arama
        g.text("\u{E721}", &g.icons, rect(16.0, 0.0, 28.0, INPUT), p.accent);
        let field = rect(54.0, 0.0, WIDTH - 230.0, INPUT - 1.0);
        let mut caret = field.left;
        if self.query.is_empty() {
            let say = if self.folder.is_some() { "Bu klasörde ve içindekilerde ara" } else { "Proje, klasör ya da dosya adı yaz" };
            g.text(say, &g.search, rect(60.0, 0.0, 500.0, INPUT - 1.0), p.text.alpha(0.38));
        } else {
            g.text(&self.query, &g.search, field, p.text);
            let width = |s: &str| g.layout(s, &g.search, INPUT).map_or(0.0, |l| l.1);
            caret += width(&format!("{}|", self.query)) - width("|") + 1.0;
        }
        g.fill(rect(caret.min(field.right), 20.0, 1.5, 18.0), 0.7, p.accent);
        let b = self.explorer_button();
        g.fill(b, round(10.0, 30.0), p.text.alpha(0.07));
        hover_fill(g, b, 10.0, lit(Over::Explorer));
        g.text("\u{E8A7}", &g.bolt, rect(b.left + 8.0, b.top, 20.0, 30.0), p.accent);
        g.text("Dosya Gezgini", &g.middle, rect(b.left + 24.0, b.top, b.right - b.left - 28.0, 29.0), p.text);

        // Sol sütun
        for (n, s) in self.side().iter().enumerate() {
            let r = s.r;
            let on = match &s.kind {
                SideKind::Home => self.folder.is_none(),
                k => k.path().is_some_and(|p| self.folder.as_deref() == Some(p)),
            };
            if on {
                g.fill(r, round(10.0, r.bottom - r.top), p.accent.alpha(0.2));
            } else {
                hover_fill(g, r, 10.0, lit(Over::Side(n)) * 0.6);
            }
            let line = |glyph: &str, name: &str| {
                g.text(glyph, &g.icons, rect(r.left + 4.0, r.top, 26.0, r.bottom - r.top), if on { p.text } else { p.accent });
                g.text(name, &g.body, rect(r.left + 36.0, r.top, r.right - r.left - 42.0, r.bottom - r.top - 1.0), p.text);
            };
            match &s.kind {
                SideKind::Head(t) => g.text(t, &g.tiny, rect(r.left + 8.0, r.top + 5.0, 160.0, 20.0), p.faint),
                SideKind::Home => line("\u{E823}", "Son kullanılanlar"),
                SideKind::Place(glyph, name, _) => line(glyph, name),
                SideKind::Drive(d) => {
                    g.text("\u{EDA2}", &g.icons, rect(r.left + 4.0, r.top, 26.0, 46.0), if on { p.text } else { p.accent });
                    g.text(&d.name, &g.body, rect(r.left + 36.0, r.top + 3.0, r.right - r.left - 108.0, 20.0), p.text);
                    g.text(&d.free, &g.note, rect(r.right - 90.0, r.top + 3.0, 82.0, 20.0), p.faint);
                    let bar = rect(r.left + 36.0, r.top + 30.0, r.right - r.left - 44.0, 4.0);
                    g.fill(bar, 2.0, p.text.alpha(0.12));
                    let part = (bar.right - bar.left) * d.full.clamp(0.02, 1.0);
                    g.fill(rect(bar.left, bar.top, part, 4.0), 2.0, if d.full > 0.92 { p.bad } else { p.accent });
                }
            }
        }
        g.fill(rect(SIDE, INPUT + 6.0, 1.0, PATH + VIEW - 10.0), 0.0, p.text.alpha(0.08));

        // Yol
        if !self.past.is_empty() {
            let r = rect(SIDE + 6.0, INPUT + 4.0, 32.0, 27.0);
            hover_fill(g, r, 9.0, lit(Over::Back));
            g.text("\u{E72B}", &g.bolt, r, p.text);
        }
        if self.folder.is_none() {
            g.text("Son kullanılanlar", &g.value, rect(SIDE + 44.0, INPUT + 4.0, 300.0, 26.0), p.text);
        } else {
            let names = self.crumbs();
            let last = names.len() - 1;
            for (n, r) in self.crumb_rects() {
                hover_fill(g, r, 9.0, lit(Over::Crumb(n)));
                g.text(&names[n].0, &g.middle, rect(r.left + 3.0, r.top, r.right - r.left - 6.0, 26.0), if n == last { p.text } else { p.faint });
                if n < last {
                    g.text("\u{E76C}", &g.bolt, rect(r.right, r.top, 14.0, 27.0), p.faint);
                }
            }
            let r = self.sort_button();
            hover_fill(g, r, 9.0, lit(Over::Sort));
            g.text(if self.by_name { "Ada göre" } else { "Son değişen" }, &g.middle, r, p.faint);
        }

        // Liste
        let mut tip = None;
        let rows = std::mem::take(&mut self.rows);
        let night = midnight();
        g.clip(rect(SIDE + 2.0, TOP, WIDTH - SIDE - 6.0, VIEW), || {
            let mut y = TOP - self.scroll.x;
            for (n, row) in rows.iter().enumerate() {
                let h = row.height();
                if y + h > TOP && y < TOP + VIEW {
                    let chosen = row.key().is_some_and(|k| k == self.chosen);
                    let over = matches!(hover, Some(Over::Row(i) | Over::Tool(i, _)) if i == n);
                    if row.key().is_some() {
                        hover_fill(g, rect(SIDE + 8.0, y + 1.0, WIDTH - SIDE - 20.0, h - 2.0), 12.0, if chosen { 1.0 } else if over { 0.6 } else { 0.0 });
                    }
                    self.paint_row(g, row, y, night, chosen || over);
                    if chosen || over {
                        let tools = self.tools(row);
                        let from = WIDTH - 20.0 - tools.len() as f32 * TOOL;
                        for (t, (glyph, name)) in tools.into_iter().enumerate() {
                            let r = rect(from + t as f32 * TOOL + 2.0, y + 7.0, TOOL - 4.0, 30.0);
                            let on = lit(Over::Tool(n, t));
                            hover_fill(g, r, 9.0, on * 1.4);
                            g.text(glyph, &g.icons, r, p.text.alpha(0.8));
                            if on > 0.0 {
                                tip = Some(name);
                            }
                        }
                    }
                }
                y += h;
            }
        });
        let empty = rows.is_empty();
        self.rows = rows;
        if empty {
            let say = match (&self.items, self.ready, self.query.is_empty()) {
                (_, false, _) => "Bakıyorum…",
                (None, ..) => "Bu klasör açılamıyor.",
                (_, _, false) => "Bu adda bir şey bulamadım.",
                _ => "Burası boş.",
            };
            g.text(say, &g.middle, rect(SIDE, TOP + 20.0, WIDTH - SIDE, 40.0), p.faint);
        }
        if self.limit() > 0.0 {
            let size = (VIEW * VIEW / self.height()).max(30.0);
            let y = TOP + (VIEW - size) * (self.scroll.x / self.limit()).clamp(0.0, 1.0);
            g.fill(rect(WIDTH - 7.0, y, 3.0, size), 1.5, p.text.alpha(0.22));
        }
        let hint = tip.unwrap_or("Çift tık ya da Enter aç    ← geri çık    → içine gir    Ctrl + Enter Dosya Gezgini'nde    Shift + Enter VS Code'da");
        g.text(hint, &g.small, rect(12.0, TOP + VIEW + 3.0, WIDTH - 24.0, FOOT - 6.0), if tip.is_some() { p.text } else { p.faint });
    }
}

impl Places {
    fn icon(&mut self, g: &Gfx, folder: bool, name: &str) -> Option<ID2D1Bitmap> {
        let end = if folder { "\\".into() } else { name.rsplit_once('.').map_or(String::new(), |n| n.1.to_lowercase()) };
        self.icons.entry(end).or_insert_with_key(|end| type_icon(end).and_then(|p| g.bitmap(&p, 32, 32))).clone()
    }

    fn paint_row(&mut self, g: &Gfx, row: &Row, y: f32, night: u32, busy: bool) {
        let p = pal();
        let left = SIDE + 58.0;
        let wide = WIDTH - left - 134.0;
        let image = rect(SIDE + 19.0, y + 9.0, 26.0, 26.0);
        match row {
            Row::Head(t) => g.text(t, &g.label, rect(SIDE + 18.0, y + 4.0, 300.0, 22.0), p.faint),
            Row::Window(_, title) => {
                if let Some(b) = self.icon(g, true, "") {
                    g.image(&b, image, 1.0);
                }
                g.text(title, &g.body, rect(left, y, wide, ROW - 1.0), p.text);
                g.text("öne getir", &g.note, rect(WIDTH - 134.0, y, 108.0, ROW), p.faint);
            }
            Row::File(e) => {
                match self.icon(g, e.folder, &e.name) {
                    Some(b) => g.image(&b, image, 1.0),
                    None => g.text(if e.folder { "\u{E8B7}" } else { "\u{E8A5}" }, &g.icons, image, p.faint),
                }
                // Klasörün içindeyken yolu tekrar yazmaya gerek yok
                let above = e.path.trim_end_matches('\\').rsplit_once('\\').map_or("", |f| f.0);
                let same = self.folder.as_deref().is_some_and(|f| f.trim_end_matches('\\').eq_ignore_ascii_case(above));
                if same {
                    g.text(&e.name, &g.body, rect(left, y, wide, ROW - 1.0), p.text);
                } else {
                    g.text(&e.name, &g.body, rect(left, y + 4.0, wide, 19.0), p.text);
                    g.text(&short(above), &g.tiny, rect(left, y + 22.0, wide, 16.0), p.faint);
                }
                if !busy {
                    let at = |t: f32| rect(WIDTH - 134.0, y + t, 108.0, 19.0);
                    if !e.folder {
                        g.text(&size_text(e.size), &g.note, at(3.0), p.text.alpha(0.75));
                    }
                    let when = if e.time >= night { format!("{:02}:{:02}", (e.time - night) / 3600 % 24, (e.time - night) / 60 % 60) } else { age(e.time) };
                    g.text(&when, &g.note, at(if e.folder { 12.0 } else { 21.0 }), p.faint);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn paths() {
        assert_eq!(parent("E:\\"), None);
        assert_eq!(parent("E:\\a").as_deref(), Some("E:\\"));
        assert_eq!(parent("E:\\a\\b").as_deref(), Some("E:\\a"));
        let pins = vec!["E:\\ORNEK".to_string()];
        assert_eq!(under("e:\\ornek\\ada\\src", &pins), "e:\\ornek\\ada");
        assert_eq!(under("E:\\ORNEK\\ada", &pins), "E:\\ORNEK\\ada");
        assert_eq!(under("E:\\ORNEK", &pins), "E:\\ORNEK");
        assert_eq!(under("E:\\ORNEKİM\\x\\y", &pins), "E:\\ORNEKİM\\x\\y");
        assert_eq!(under("C:\\şü", &pins), "C:\\şü");
    }

    /// En küçük kısayol: başlık, yol bilgisi (eski ya da Unicode düzen).
    fn link(base: &str, unicode: bool) -> Vec<u8> {
        let mut b = vec![0u8; 0x4C];
        b[0] = 0x4C;
        b[0x14] = 0x2; // yol bilgisi var, kabuk kimliği yok
        let head = if unicode { 0x24 } else { 0x1C };
        let mut info = vec![0u8; head];
        let put = |info: &mut Vec<u8>, at: usize, v: usize| info[at..at + 4].copy_from_slice(&(v as u32).to_le_bytes());
        put(&mut info, 4, head);
        put(&mut info, 8, 1);
        let ansi_at = info.len();
        info.extend(base.bytes().filter(u8::is_ascii));
        info.push(0);
        let suffix_at = info.len();
        info.push(0);
        put(&mut info, 0x10, ansi_at);
        put(&mut info, 0x18, suffix_at);
        if unicode {
            let wide_at = info.len();
            info.extend(base.encode_utf16().chain([0]).flat_map(u16::to_le_bytes));
            let wide_suffix = info.len();
            info.extend([0, 0]);
            put(&mut info, 0x1C, wide_at);
            put(&mut info, 0x20, wide_suffix);
        }
        let size = info.len();
        put(&mut info, 0, size);
        b.extend(info);
        b
    }

    #[test]
    fn shortcut_files() {
        assert_eq!(link_path(&link("C:\\Users\\a\\rapor.txt", false)).as_deref(), Some("C:\\Users\\a\\rapor.txt"));
        assert_eq!(link_path(&link("D:\\Proje\\şema.png", true)).as_deref(), Some("D:\\Proje\\şema.png"));
        let mut web = link("C:\\x", false);
        web[0x14] = 0; // yerel yolu olmayan (internet) kısayolu
        assert_eq!(link_path(&web), None);
        assert_eq!(link_path(b"not a link"), None);
        assert_eq!(link_path(&link("C:\\x", false)[..0x50]), None); // yarım dosya taşmasın
    }

    /// Bu bilgisayarın son kullanılanlarında kabukla aynı sonucu veriyor mu? (elle: cargo test -- --ignored)
    #[test]
    #[ignore]
    fn same_as_shell() {
        let _ = unsafe { CoInitializeEx(None, COINIT_APARTMENTTHREADED) };
        let place = std::env::var("APPDATA").unwrap() + "\\Microsoft\\Windows\\Recent";
        let (mut same, mut differ) = (0, vec![]);
        for e in std::fs::read_dir(place).unwrap().flatten().filter(|e| e.path().extension().is_some_and(|x| x == "lnk")) {
            let p = e.path().to_string_lossy().to_string();
            let (ours, theirs) = (target(&p), shell_target(&p).filter(|t| t.contains(":\\")));
            if ours.as_deref().map(str::to_lowercase) == theirs.as_deref().map(str::to_lowercase) {
                same += 1;
            } else {
                differ.push((p.rsplit('\\').next().unwrap().to_string(), ours, theirs));
            }
        }
        println!("aynı: {same}, farklı: {}", differ.len());
        differ.iter().for_each(|d| println!("  {d:?}"));
    }
}
