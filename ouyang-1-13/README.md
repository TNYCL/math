# Kısıtlı toplam kümeleri ve Ouyang’ın 1.13 numaralı varsayımı

**Boş olmayan kümeler için eşitsizlik bütün asal sayılarda geçerlidir.** Üstelik izin verilen her boyut çifti için tam minimumu belirledik. İfadeyi doğrudan kontrol etmek için [Ouyang/Exact.lean](Ouyang/Exact.lean) dosyasındaki `ouyang_explicit`, `ouyang_explicit_iff` ve `exact_minimum` teoremleriyle başlayın. Üç teoremin de ifadesi yalnızca Lean ve Mathlib tanımlarını kullanır.

[5 sayfalık sonuç raporu](paper/Ouyang-1.13-sonuc-raporu.pdf) · [25 sayfalık teknik not](paper/Ouyang-1.13-teknik-not.pdf) · [Etkileşimli tablo](paper/Ouyang-1.13-tablo.html) · [Teknik notun metni](paper/katmanlar.md) · [Denetim özeti](paper/denetim.txt)

13 Aralık 2026 tarihli inceleme taslağıdır. Bağımsız hakem değerlendirmesi yapılmadı. Bilimsel öncelik iddiasında bulunmuyoruz. [TNYCL/math](https://github.com/TNYCL/math) deposu Apache-2.0 lisansıyla yayımlanmıştır.

## Soru ve kesin sonuç

$p$ asal, $A,B\subseteq\mathbb F_p$, $m=|A|$, $n=|B|$, $n\le m$ ve $m+2n\le p$ olsun. $f:B\to A$ herhangi bir fonksiyondur. Aynı sütunun birden fazla satırda silinmesine izin verilir. Bütün toplamlar $p$ modülünde alınır.

$$
S=\{a+b : a\in A,\ b\in B,\ a\ne f(b)\}.
$$

Sabit $p,m,n$ için, tüm uygun $A,B,f$ seçimleri arasında en küçük değer şöyledir.

| Satır sayısı | En küçük farklı toplam sayısı | Açıklama |
|---|---|---|
| $n=0$ | $0$ | Satır yoktur. |
| $n=1$ | $m-1$ | Tek satırda bütün toplamlar farklıdır ve biri silinir. |
| $n\ge2$ | $m+n-3$ | Alt sınır kanıtlanır ve her boyut çifti için eşitlik örneği vardır. |

[Minghui Ouyang’ın makalesinin 4. sayfasındaki 1.13](https://arxiv.org/pdf/2503.09121v3#page=4), $|S|\ge m+n-3$ eşitsizliğini sorar. [MathDB 367492](https://mathdb.com/p/367492/the-small-set-function-restricted-sumset-conjecture) silme kuralını açık küme gösterimiyle verir. [Makalenin dergi kaydı](https://doi.org/10.1112/mtk.70045) Mathematika 71 (2025), e70045’tir.

**Boş küme ayrıntısı.** Yazılı koşullar $B$’nin boş olmasını açıkça dışlamıyor. Buna izin verilirse ihlal tam olarak $B=\varnothing$ ve $m\ge4$ iken olur. Örneğin $p=5$, $A=\{0,1,2,3\}$ ve $B=\varnothing$ için sol taraf 0, sağ taraf 1’dir. Bu durum, boş olmayan kümeler için kanıtlanan sonuçtan ayrıdır.

**Eşitlik örneği.** $n\ge2$ için $A=\{0,\ldots,m-1\}$, $B=\{0,\ldots,n-1\}$, $f(0)=0$ ve diğer satırlarda $f(b)=m-1$ seçin. Tam $1,\ldots,m+n-3$ kalır. [Örnek ailesi](Ouyang/Sharpness.lean) ve [rapordaki somut tablo](verification/Illustration.lean) Lean’de kontrol edilebilir.

## 2 katsayısı küçültülebilir mi?

[Ouyang/Coefficient.lean](Ouyang/Coefficient.lean) içindeki `coefficient_iff`, $m+cn\le p$ koşulunun tüm asal sayılarda ve boş olmayan tüm uygun küme çiftlerinde yeterli olması için gerek ve yeter şartın $c\ge2$ olduğunu gösterir. $c\ge2$ yönü doğrudan ana teoremden gelir.

Ters yön için [Ouyang’ın Lev’e atfettiği örnek ailesinin](https://arxiv.org/pdf/2503.09121v3#page=10) $\ell=1$ durumunu kullandık. $c<2$ için $k\ge5$ ve $(2-c)(k+2)>6$ seçelim. Her $p\ge3k$ asalı için $m=p-2k+2$ ve $n=k+2$ boyutlarında, $m+cn<p$ ve $|S|=m+n-4$ sağlayan örnekler vardır. Tümünde $m+2n=p+6$ olduğu için bunlar 1.13’ün kapsamı dışındadır. Bu hesap $m+2n\le p+d$ biçiminde eklenebilecek en büyük $d$ değerini belirlemez.

$p=17$, $k=5$ somut örneğinde $A=\{0,5,10,11,12,13,14,15,16\}$ ve $B=\{0,11,12,13,14,15,16\}$. $f(0)=0$, $f(11)=10$ ve diğer beş satırda $f(b)=5$ seçilir. $S=\{5,\ldots,16\}$. Burada $9+7<17$ sağlanırken $12<9+7-3=13$ olur. `lev_seventeen` bu tabloyu doğrudan denetler.

## Örneklerle deneme

[Etkileşimli sayfayı](paper/Ouyang-1.13-tablo.html) çevrimdışı açabilirsiniz. Her satırda bir hücre seçin. Çemberdeki bir sayıya dokununca o değeri veren hücreler işaretlenir. Alttaki çubuklar, sabit $A,B$ için kaç fonksiyonun kaç farklı toplam bıraktığını verir.

`python3 verification/illustration_counts.py` bu üç sabit tabloyu bağımsız bir yöntemle, her fonksiyonu tek tek deneyerek sayar. Python 3.10 veya üzeri gerekir. 13’teki örnekte 625 seçimin 38’i altı toplam bırakır. 17’deki örnekte 4.782.969 seçimin yalnız biri on iki toplam bırakır. Bu ek hesap genel kanıtta kullanılmaz.

## Kanıtı çalıştırma

Proje Lean 4.36.0 ve Mathlib v4.36.0 kullanır. [lean-toolchain](lean-toolchain) Lean sürümünü, [lake-manifest.json](lake-manifest.json) dokuz paketin tam sürümlerini sabitler. Mathlib kaynak sürümü `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` olarak kayıtlıdır.

Depoyu indirdikten sonra `ouyang-1-13` klasörüne geçin. Yeni bir makinede Git, [Elan](https://lean-lang.org/install/) ve Python 3 gerekir. Betikler macOS ve Linux’ta POSIX kabuğu içindir. İlk derleme için internet gerekir. Betikler, `work/tools/lean` altında taşınabilir Lean kurulumu varsa onu kullanır. Bu kurulum kaynak arşivine dâhil değildir.

```sh
./verify.sh
```

Betik projeyi derler, on iki ana sonucun ifadelerini ve aksiyomlarını yazdırır. Bu sonuçlardan biri `propext`, `Classical.choice` ve `Quot.sound` dışında bir aksiyoma dayanıyorsa hata verir. Ardından iki örneği, bir polinom özdeşliğini ve tamsayı belgelerinin ikinci uygulamasını denetler. Python tarafında bu aşamada yalnızca standart kütüphane kullanılır. Örnek olarak Python 3.13.2 ile denendi.

```sh
./verify.sh --replay
```

Bu komut aynı denetimlerden sonra [Replay.lean](verification/Replay.lean) ile proje dışı bağımlılıklardan başlayarak yerel modülleri bağımlılık sırasıyla Lean çekirdeğine yeniden gönderir. Yerel aksiyomları, eksik ispatları ve atlanan bir teoremi hata sayar. Derleyicinin çalıştırma için oluşturduğu yedi yardımcı tanımın adını ayrıca bildirir. Bunlar kanıtların parçası değildir. Bu aşama Lean’in kendi çekirdeğini kullanır. Kaynak paketinin bütünlüğü, dosya kökünde `shasum -a 256 -c SHA256SUMS` ile kontrol edilebilir.

Yalnız biçimsel kanıt için `lake build` yeterlidir. Lean’in kurulu olduğu bir kabukta ek denetimler ayrı ayrı da çalıştırılabilir.

```sh
lake build
lake env lean verification/Statement.lean
lake env lean verification/Audit.lean
lake env lean verification/Illustration.lean
lake env lean verification/Arithmetic.lean
lake env lean verification/Worked.lean
python3 verification/check_tables.py
```

[Statement.lean](verification/Statement.lean) tanımları ve nihai ifadeleri, [Audit.lean](verification/Audit.lean) seçilen 201 sonucun aksiyomlarını gösterir. [Illustration.lean](verification/Illustration.lean) sonuç raporunun ikinci sayfasını, [Arithmetic.lean](verification/Arithmetic.lean) teknik notun 28. bölümünü, [Worked.lean](verification/Worked.lean) ise 41. bölümdeki örnek belgeyi denetler.

## Bağımlılıklarıyla dışa aktarıp denetleme

Aşağıdaki seçenekler aynı on iki sonucu, ihtiyaç duydukları Mathlib ve Lean bildirimlerini de içeren tek bir yerel dosyaya çıkarır. Dosya yaklaşık 230 MiB tutar ve betik sona erince silinir. Her üç komut da önce adları ve aksiyomları sayar.

```sh
./verification/external.sh --inspect
./verification/external.sh --kernel
./verification/external.sh --nanoda
```

- `--inspect` dosyada on iki sonucun ve tam olarak üç aksiyomun bulunduğunu kontrol eder. Kendi başına ispat doğrulamaz.
- `--kernel` dışa aktarılan veriyi `leanchecker --from-export` ile boş bir Lean çekirdeğinden başlayarak denetler.
- `--nanoda` Rust ile yazılmış ayrı bir tip denetleyicisini çalıştırır. [Yapılandırma](verification/nanoda.json) sadece üç standart aksiyoma izin verir, bilinmeyen aksiyom veya eksik hedef adında hata üretir.

Yerel denetimde Lean çekirdeği 197 modüldeki 7.249 teoremi yeniden kontrol etti. Dışa aktarılan 12 sonucun bağımlılıklarıyla birlikte 22.030 bildirimi Nanoda kabul etti. Aynı dışa aktarım boş bir Lean çekirdeğinde de başarıyla denetlendi. Özgün soruyla eşleşmeyi ve yazılı açıklamayı ayrıca incelemek gerekir. [Lean’in kanıt denetimi kılavuzu](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) farklı kontrollerin amacını açıklar.

## İspatın ana adımları

1. İhlal olsaydı eksik toplamlardan $p+4-m-n$ elemanlı bir $T$ seçilebilirdi. Her $b\in B$ için $(A+b)\cap T$ en fazla bir elemanlı olurdu. [İndirgeme](Ouyang/Reduction.lean) bunun iki yönünü gösterir.
2. $x=\min(m,|T|)$ yazalım. Kesişim sayımları, kaydırmalarda kaybolan eleman sayıları ve büyüme eşitsizlikleri, bir ihlalde [en az dokuz satır ile $x\le96$](Ouyang/NinetySix.lean) ve [en fazla 251 büyüklüğünde bir asal](Ouyang/Byte.lean) gerektirir.
3. Geriye 29–251 arasında 45 asal ve 41.415 olası $(p,n,x)$ üçlüsü kalır. Her üçlü çok sayıda küme çiftini temsil edebilir. İkinci ve üçüncü momentlere dayanan ek testler kalan seçenekleri daraltır.
4. [Tamsayı belgeleri](Ouyang/Tables) geçerli eşitsizliklerin ağırlıklı toplamlarıyla çelişki verir. [Denetleyici](Ouyang/Certificate.lean) 4.355 belgeyi, [aralık taraması](Ouyang/Scans) gerekebilecek her durumun kapsandığını Lean içinde doğrular. Tablolardaki çarpanlar yaklaşık hesapla aranmış olsa da her kontrol tam sayılarla yapılır.
5. [Asallar listesinin eksiksizliği](Ouyang/Conclusion.lean) ve [ana çıkarım](Ouyang/Main.lean) bütün asalları kapsar. [Son ifadeler](Ouyang/Exact.lean) doğrudan $f:B\to A$ kullanır. Eşitsizlik tamsayılar üzerinden yazıldığı için $m+n<3$ durumunda da çıkarma anlamı açıktır.

## Sayısal veriyi yeniden üretme

Kanıtın tamamı `Ouyang.lean` ve `Ouyang/` altındadır. Ana ispat için sayısal çözücü, Rust, deney sonuçları veya Python gerekmez. [check_tables.py](verification/check_tables.py) ayrı bir uygulama olarak aralıkları tekrar sayar, her tamsayı eşitsizliğini paketleme yapmadan değerlendirir ve son adayların kapsanmasını kontrol eder.

Yeni katsayılar aramak isterseniz yalıtılmış ortamda, daha önce kullanılmamış bir çıktı yoluyla çalışın. Python 3.13.2 üzerinde aşağıdaki sürümlerle sınandı. `discover.py` mevcut sonuç dosyasının üzerine yazmaz.

```sh
python3 -m venv work/research
work/research/bin/python -m pip install -r verification/requirements-search.txt
work/research/bin/python verification/discover.py work/new.jsonl
python3 verification/emit_tables.py work/new.jsonl --output work/regenerated
python3 verification/check_tables.py --directory work/regenerated
diff -qr Ouyang/Tables work/regenerated
```

Kayıtlı ortamda yeniden aranan 1.494 grup, 45 Lean dosyasını bayt bayt aynı üretti. Farklı çözücü sürümlerinde geçerli başka çarpanlar çıkabilir. Böyle bir durumda sayısal ve biçimsel denetimler yeni veriye de uygulanmalıdır. Tarama dosyalarını mevcut kaynaklara dokunmadan yeniden üretmek için aşağıdaki komutlar kullanılabilir.

```sh
mkdir -p work/scans
(cd work/scans && python3 ../../verification/emit_scans.py)
diff -qr Ouyang/Scans work/scans/Ouyang/Scans
```

İlk karşı örnek aramasının kodu ve kapsamı [search/README.md](search/README.md) içinde yer alır. `certificates/` o deneylerin günlükleridir. Son ispatta kullanılan doğrulanmış tamsayı verileri `Ouyang/Tables/` içindedir.
