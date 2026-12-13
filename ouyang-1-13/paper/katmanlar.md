# Kısıtlı toplam kümeleri

Ouyang’ın 1.13 numaralı varsayımı için Lean 4 kanıtı. 13 Aralık 2026 tarihli teknik inceleme taslağı.

**Özet.** $p$ asal, $A,B\subseteq\mathbb F_p$, $1\le n=|B|\le m=|A|$ ve $m+2n\le p$ olsun. Her $b\in B$ için bir $f(b)\in A$ seçip $a=f(b)$ olan çiftleri yasaklayalım. Kalan çiftlerin en az $|A|+|B|-3$ farklı toplam verdiğini kanıtlıyoruz. Aynı sütun birden fazla kez yasaklanabilir. $|B|\ge2$ olduğunda eşitlik her uygun boyut çifti için mümkündür. Ayrıca $m+cn\le p$ biçimindeki koşullarda en küçük geçerli katsayı $c=2$’dir.

İspatın ilk kısmı, varsayımsal bir karşı örnekte $p\le251$ olması gerektiğini gösterir. Sonlu kısımda kesişimlerin birinci, ikinci ve üçüncü momentleri ile öteleme kayıplarını karşılaştırırız. Böylece kümeleri tek tek üretmeden, tam sayılarla doğrulanan 4 355 belgeyle kalan durumları eleriz. **Ouyang.ouyang_explicit** iddiayı doğrudan küme gösterimiyle, **Ouyang.exact_minimum** ise her boyut çifti için minimumu verir.

Soru, M. Ouyang’ın [On restricted sumsets with bounded degree relations](https://arxiv.org/pdf/2503.09121v3#page=4) başlıklı çalışmasındaki 1.13 numaralı varsayımdan alınmıştır. [Yayımlanmış sürüme](https://doi.org/10.1112/mtk.70045) de erişilebilir. Boş kümelerin rolü Bölüm 43’te ele alınır. Bu çalışma için henüz bağımsız bir hakem değerlendirmesi yapılmadı. Literatürde öncelik iddiasında bulunmuyoruz.

**Okuma yolu.** Bölüm 1–2 problemi eşdeğer bir engel koşuluna çevirir. Bölüm 9 ana sayım fikrini, Bölüm 16 onu güçlendiren adımı verir. Bölüm 29 ve 33 sayısal sınırları toplar. Bölüm 34–42 sonlu denetimi açıklar. Bölüm 41 tek bir belgeyi ayrıntılı işler. Bölüm 43–45 eşitliği, katsayının keskinliğini ve doğrulamayı ele alır.

## 1. Asıl soru

$p$ asal, $A,B\subseteq\mathbb F_p$, $1\le n=|B|\le m=|A|$ ve $m+2n\le p$ olsun. Her $b\in B$ satırında tek bir $f(b)\in A$ sütunu yasaklanıyor. Birden fazla satır aynı sütunu yasaklayabilir. Kalan toplamlar

$$S=\bigcup_{b\in B}\big((A\setminus\{f(b)\})+b\big)$$

kümesini verir. İddia $|S|\ge m+n-3$ biçimindedir. Bir karşı örnek için $|S|\le m+n-4$ gerekir.

**Ouyang.ouyang_explicit** doğrudan $f:B\to A$ kullanır ve iki tarafı tamsayı olarak karşılaştırır. İspatın içinde $f$ bütün cisme genişletilir. Yalnızca $B$ üzerindeki değerleri önemlidir. Doğal sayılarda çıkarmanın sıfırda kesilmesini önlemek için ara sonuçlar $m+n\le |S|+3$ olarak yazılır.

## 2. Eksik toplamlar

Bir ihlalde, $S$'nin tümleyeninden tam $p+4-m-n$ elemanlı bir $T$ seçilebilir. Her $b\in B$ için $|(A+b)\cap T|\le 1$ olur. Ters yönde, böyle bir kesişimin tek elemanını veren sütunu, kesişim boşsa herhangi bir sütunu silmek yeterlidir. Bu iki yönü **Ouyang.counterexample_iff_obstruction** kanıtlar. Eksik toplamları inceleme fikri Ouyang'ın makalesinde de kullanılır.

Aynı satır kümesi için $(A,T)$ yerine $(-T,-A)$ alınabilir. Nitekim $a+b=t$ eşitliği $(-t)+b=-a$ ile eşdeğerdir. İki taraftan eleman sayısı küçük olanı $X$, karşı taraftakini $Y$ ile gösterelim. O zaman $x=|X|=\min(m,p+4-m-n)$, $y=|Y|\ge x$ ve $x+y+n=p+4$ olur. $D=\mathbb F_p\setminus Y$ yazarsak

$$d=|D|=x+n-4,\qquad x\ge n,\qquad p\ge 2x+n-4.$$

Yer değiştirme sonrasında özgün kapasite koşulunu ikinci kez varsaymıyoruz. Bu simetri **Ouyang.avoids_dual** içinde doğrulanır.

## 3. Bir şekil koşulu

Tablodaki toplamlar $w(a+b)=g(a)+h(b)$ şeklinde sıralanabiliyorsa, $g,h$ farklı elemanlara farklı doğal sayılar veriyorsa ve $n\ge2$ ise sonuç doğrudan elde edilir. En küçük ve en büyük $h$ değerli iki uç satırı seçelim. Aradaki $n-2$ satır, en çok $n-2$ sütunu yasaklayabilir. Dolayısıyla bu satırların hiçbirinde yasaklanmayan bir $a_0$ sütunu vardır.

İlk satırda $g(a)\le g(a_0)$ olanları, ortadaki satırlarda $a_0$'ı, son satırda $g(a)\ge g(a_0)$ olanları seçelim. Bu yolun toplamları farklıdır. İki uçta silinmeden önce en az $m+1$ hücre ve orta bölümde $n-2$ hücre vardır. Uçlarda en çok iki kayıpla $m+n-3$ toplam kalır.

Bir ihlalde $A+B$ en çok $m+2n-4\le p-4$ elemanlıdır. $A$ veya $B$ sıfırdan farklı bir adımla tek bir aritmetik diziyse, $A+B$ dışındaki bir kalıntıda çevrimi kesip adımı bire ölçekleyebiliriz. Her satırdaki dizi bu kesimi geçmez. Böylece gereken sıralama oluşur. Lean'de **Ouyang.rectifiable_bound**, **Ouyang.rectifiable_of_run** ve **Ouyang.one_run_bound** bu adımları doğrular.

## 4. Katman toplamı

Her $u\in\mathbb F_p$ için $g(u)=|(X+u)\setminus D|$ tanımlayalım. $H_i=\{u:g(u)\le i\}$ olsun. $B\subseteq H_1$. Bir $u$ kaydırması $H_0,\ldots,H_{x-1}$ içinde tam $x-g(u)$ kez geçer. Diğer yandan, her $(a,s)\in X\times D$ için $a+u=s$ eşitliğini sağlayan tek bir $u$ vardır. Dolayısıyla

$$\sum_{i=0}^{x-1}|H_i|=xd.$$

Üç küme için $|P\setminus R|\le|P\setminus Q|+|Q\setminus R|$ eşitsizliğinden

$$g(u+v-w)\le g(u)+g(v)+g(w)+d-x$$

çıkar. $v,w\in B$ ise $H_i+(B-B)\subseteq H_{i+n-2}$. Cauchy–Davenport teoremiyle, boş olmayan $H_i$ için

$$|H_{i+n-2}|\ge\min\{p,|H_i|+|B-B|-1\}.$$

$\delta\le |B-B|-1$ ve $n\ge3$ için gerekli sayısal eşitsizlik

$$\sum_{i=0}^{x-2}\min\{p,n+\lfloor i/(n-2)\rfloor\delta\}\le x(x+n-4)$$

olur. Burada $H_0$ atılmıştır. **Ouyang.layer_sum**, **Ouyang.loss_three**, **Ouyang.layer_growth** ve **Ouyang.layer_test** bu hesapları doğrular.

## 5. Kare sınırı

$k=n-2$ için $|B-B|-1\ge2k+2$ alınabilir. $x\ge k^2+1$ varsayalım. $p\ge2(x-1)+k$ olduğundan ilk $k^2$ terimde $p$ üst sınırı kayıp yaratmaz. $j\le k$ için ilk $jk$ terimin toplamı $jk(j(k+1)+1)$ eder. $i\ge k^2$ için $\lfloor i/k\rfloor\ge k> i\bmod k$ olduğundan sonraki her terim en az $2i+k+2$ olur. Bu nedenle $x-1$ terimin toplamı en az $(x-1)(x+k)$ olur. Bu miktar $x(x+n-4)$ değerini $x-k>0$ kadar aşar. Çelişki, her ihlalde

$$\min(m,p+4-m-n)\le (n-2)^2$$

olduğunu gösterir. **Ouyang.square_obstruction** ve **Ouyang.square_bound** bu sonucu kanıtlar.

## 6. Satır çiftlerinden gelen ek bilgi

$\lambda(u)=|(X+u)\setminus X|$, $L_i=\{u:\lambda(u)\le i\}$ ve $q_i=|L_i\setminus\{0\}|$ olsun. $\lambda(u)=\lambda(-u)$ olduğundan tek asal sayılarda $q_i$ çifttir. Aritmetik dizi durumunu önceden dışladığımız için Vosper teoremi $|B-B|\ge2n$ verir. Sıfır dışındaki farkları işaretleriyle eşlemek bu alt sınırı $2n+1$ yapar. Aynı teorem $B+L_i\subseteq H_{i+1}$ ile birlikte, $q_i>0$ iken

$$|H_{i+1}|\ge\min(p-1,n+q_i+1)$$

sonucunu verir. Vosper teoreminin bu ispatta kullanılan yönü **Ouyang.run_of_critical** ve **Ouyang.vosper_bound** içinde Cauchy–Davenport'tan türetilmiştir.

Her satırın $D$ içinde kalan elemanlarından $x-1$ tanesini seçelim. $D$ içinde seçilmemiş $r=n-3$ yerin kümesi $V_b$ olsun. İki satır için

$$\lambda(b-c)+|V_b\cap V_c|\le r+1.$$

Bir nokta $t$ farklı $V_b$ içinde bulunuyorsa tüm sıralı kesişimlere $t^2$ katkıda bulunur. Her doğal sayı $j$ için $t^2\ge (2j+1)t-j(j+1)$ vardır. Aynı zamanda her sıfır dışı fark en fazla $n-2$ sıralı satır çiftinde görülür. Aksi durumda $B$ tek bir aritmetik dizi olurdu. Köşegen katkısı $nr$ olduğundan

$$(2j+1)nr\le nr+(n-2)\sum_{i=1}^{r}q_i+d\,j(j+1).$$

Bu eşitsizlik **Ouyang.energy_layers** içinde doğrulanır. **Ouyang.layer_gain**, **Ouyang.direction_even** ve **Ouyang.large_first_jump** bu bilgiyi tekrar katman toplamına taşır.

## 7. Küçük satır sayıları

Bir veya iki satırda tek bir satırın $m-1$ farklı toplamı yeterlidir. Üç satırda ihlal varsa her satır silme sonrasında aynı $m-1$ toplamı verir. Bu durumda $S-B\subseteq A$ olur. Oysa Cauchy–Davenport ile $|S-B|\ge m+1$. Bunu **Ouyang.at_most_three_rows** doğrular.

Dört satırda Bölüm 5 ile $x=4$ ve $d=4$ gerekir. İlk üç pozitif katman en az $4,4,10$ eleman içerir. Toplam $xd=16$ değerini aşar. Beş satırda $x\le8$ ise iki satırın ortak boşlukları ayrıca sayılır. Altı ve yedi satırda Bölüm 6’daki kesişim eşitsizliğinin özellikle $j=2$ hâli kullanılır.

Yedi satır ve $x=7$ örneğinde $d=10$, $r=4$ olur. Kesişim eşitsizliği $5\sum_{i=1}^4 q_i\ge52$ verir. Terimlerin çift olmasından dolayı toplam en az $12$ olur. Eğer bütün farklı satır çiftlerinin ortak boşluk sayısı en fazla bir olsaydı köşegen dışı katkı en çok $7\cdot 6=42$ olurdu. Dolayısıyla bir çiftin en az iki ortak boşluğu vardır ve $q_3,q_4>0$ olur. İlk beş pozitif katmanın toplamı en az $35+12+2=49$ olur. Herhangi biri $p-1$ sınırına ulaşmışsa zaten bu toplam en az $4\cdot7+22=50$ olur. Altıncı katmanın en az $22$ elemanı vardır. Toplam $71$ veya daha büyüktür. Oysa $xd=70$ olmalıdır.

Bütün $x$ değerleri için ayrıntılar **Ouyang.at_most_seven_rows** teoreminde ve dayandığı dosyalardadır. Bu kanıt herhangi bir dış tarama sonucunu kullanmaz.

## 8. Satırlarda tek eksikli aritmetik diziler

$B$, $n+1$ terimden oluşan bir aritmetik dizinin içindeki bir terim silinerek elde edilsin. Diziyi gerekirse tersten yazarız. Böylece $P(i)=u+i d$ ve $d\ne0$ olmak üzere, $0,\ldots,n$ arasından çıkarılan $h$ indisi için $2h\ge n$ ve $h<n$ olur.

Önce $A+P(\{0,\ldots,n-1\})$ içinde bir $s$ sayısının eksik olduğunu varsayalım. Bir $a\in A$ için $(s-a-u)/d$ ifadesinin $0,\ldots,p-1$ arasındaki temsilcisi $j$ ise $j\ge n$ olur. Sütuna $p-1-j$, $P(i)$ satırına $i$ ağırlığını verelim. İkisinin toplamı $p$'den küçük olup $(a+P(i)-s)/d-1$ kalıntısını temsil eder. Dolayısıyla 3. bölümden istenen sınır çıkar. Bu adım **Ouyang.rectifiable_of_cut** içinde doğrulanır.

Şimdi ilk $n$ terimle elde edilen toplamların tüm cismi kapladığını ve bir ihlal olduğunu varsayalım. $C=B\setminus\{P(n)\}$ satırlarının yasak toplamlarını $T$'den çıkarınca elde edilen $V$ kümesi için $v=|V|\ge |T|-n+1\ge5$ olur. Her $t\in V$ sayısının ilk $n$ terimle bir gösterimi vardır. Bu gösterim zorunlu olarak silinmiş $P(h)$ terimini kullanır. Bu nedenle $t-P(h)\in A$ fakat $0\le i<h$ için $t-P(i)\notin A$.

$t,s\in V$ ve $0\le i<j<h$ için $t-P(i)=s-P(j)$ olsaydı $t-P(h-j+i)=s-P(h)\in A$ çıkardı. Dolayısıyla $(t,i)\mapsto t-P(i)$, $V\times\{0,\ldots,h-1\}$ kümesini $A$'nın tümleyenine birebir taşır. Buradan

$$vh\le p-m=|T|+n-4\le v+2n-5$$

elde edilir. Oysa $n\ge4$, $v\ge5$ için $2vh\ge vn>2(v+2n-5)$ olur. En fazla üç satır içeren durumlar Bölüm 7’de ele alınmıştı. Lean'de **Ouyang.pack_holes** ile **Ouyang.single_hole_bound** bu argümanı doğrular.

## 9. İkinci momentten doğrusal sınır

Bu bölümde $n\ge4$, $x=|X|\le y=|Y|$, $n\le x$, $x+y+n=p+4$ ve $|(X+b)\cap Y|\le1$ varsayılsın. Bölüm 2'deki yer değiştirme bu koşulları sağlıyor. Bir engelin **$x+8\le 3n$** koşulunu sağlaması gerektiğini göstereceğiz.

$$g(b)=|(X+b)\cap Y|,\qquad r_Z(u)=|Z\cap(Z+u)|,\qquad \lambda_Z(u)=|Z|-r_Z(u),\qquad c=\max_b g(b).$$

Bütün toplamlar $\mathbb F_p$ üzerindedir. İlk olarak $\sum_b g(b)=xy$ ve $\sum_u r_X(u)=x^2$. Ayrıca

$$E=\sum_b g(b)^2=\sum_u r_X(u)r_Y(u).$$

İki tarafta da $a+b=t$, $a'+b=t'$ eşitliklerini sağlayan $a,a'\in X$, $t,t'\in Y$ dörtlüleri sayılır. Sağ tarafta ortak fark $u=a'-a=t'-t$ sabitlenir. Lean'de **Ouyang.hits_weighted**, **Ouyang.hits_sum** ve **Ouyang.hits_energy** bu eşitlikleri verir.

$B$ üstünde $g\le1$ olduğundan $xy\le n+(x+y-4)c$. Buradan $2c\ge x+2$ çıkar. Aksine $2c\le x+1$ olsaydı

$$0\ge 2xy-2n-(x+y-4)(x+1)=(y-x)(x-1)+2(x-n)+4>0$$

olurdu. Özellikle $c>1$.

### Ağırlıklı sayım

$F(z)=(c-z)(x+1-z)$ ve $W(u)=(c-1-\lambda_Y(u))_+r_X(u)$ olsun. Pozitif kısım $a_+=\max(a,0)$ biçiminde tanımlıdır. Bir $b\in B$ satırını $u$ kadar öteleyince kesişimdeki artış her iki kümenin de kaybıyla sınırlıdır. Yani

$$g(b+u)\le1+\min(\lambda_X(u),\lambda_Y(u)),\qquad W(u)\le F(g(b+u)).$$

Bir $k\ge0$ tamsayısı için $U=\{u\ne0:W(u)>k\}$, $V=\{b\notin B:F(g(b))>k\}$ alalım. O zaman $B+(U\cup\{0\})\subseteq B\cup V$. $g(s)=c$ olan bir $s$ noktası bu birleşimin dışındadır. Cauchy–Davenport bu nedenle $n+|U|\le n+|V|$ verir. Tüm $k$ değerleri üzerinden toplayınca

$$\sum_{u\ne0} W(u)\le\sum_{b\notin B} F(g(b)).$$

Bu karşılaştırmada kaydırmaları sıralamaya gerek yoktur. Lean'de **Ouyang.hits_shift**, **Ouyang.weight_shift**, **Ouyang.sum_of_thresholds** ve **Ouyang.excess_sum** kullanılır.

### Ortak terimlerin iptali

$L=y+1-c$ yazalım. Her $u$ için $r_X(u)r_Y(u)\le Lr_X(u)+W(u)$. $u=0$ terimini tam değeriyle alırsak

$$E+Lx\le xy+Lx^2+\sum_{b\notin B}F(g(b)).$$

Öte yandan $\sum_b F(g(b))=pc(x+1)-(c+x+1)xy+E$ ve $\sum_{b\in B}F(g(b))\ge nc(x+1)-n(c+x)$. Yerine koyduğumuzda iki $E$ terimi birbirini götürür. $p=x+y+n-4$ kullanılırsa

$$x+4c+(x-n)c+(y-x)(x-c)\le nx$$

çıkar. Son terim negatif olamaz. $2c\ge x+2$ ile $8x+x^2+8\le3nx+2n$ bulunur. $x\ge3n-7$ olsaydı $x+8\le2n$ gerekirdi. Bu da $x\ge3n-7$ ile çelişir.

**Ouyang.moment_upper**, **Ouyang.moment_condition**, **Ouyang.linear_obstruction** ve **Ouyang.linear_bound** bu sonucu doğrular. Örneğin $n=20$ için kare sınırı $x\le324$ iken bu hesap $x\le52$ verir. $x$ iki taraftan küçüğüdür. Bu sınır tek başına $p$'yi veya $m$'yi yukarıdan sınırlamaz.

## 10. Satır kümesinin iki parçalı olduğu yön

Şimdi $n\ge8$ olsun. Bir engel varsa, $\lambda_B(d)\le2$ olan sıfır dışı doğrultuların hepsi, varsa, aynı $\{d,-d\}$ çiftine aittir. Bunu şöyle kanıtlarız.

Tek parça ve tek eksikli dizi daha önce elendi. Dolayısıyla $d$ adımında tam iki parça vardır. Bu yönde diziyi baştan numaralandırdığımızda dolu kısımlar $[0,l)$ ve $[l+g,l+g+s)$, aradaki boşluklar $g,w$ uzunluğundadır. Yönü ve başlangıcı, $2\le g\le w$ olacak biçimde seçebiliriz. Gerçekten, bir boşluğun uzunluğu bir olsaydı tek eksikli dizi elde edilirdi. $p\ge3n$ nedeniyle $w\ge n$.

Bir başka yönü işarete kadar $kd$, $1\le k<p/2$ biçiminde yazalım ve kaybının en çok iki olduğunu varsayalım.

* $k\le w$ için son parçanın son $\min(k,s)$ elemanı boşluğa düşer. Ayrıca ilk parçaya en çok $(l-k)_+$, ikinci parçaya en çok $s$ eleman düşer. Dolayısıyla $\min(k,l)$ ve $\min(k,s)$ en çok ikidir. $l+s=n\ge8$ olduğundan $k\le2$. $k=2$ için iki boşluk da en az iki uzunluğunda olduğu için en az üç eleman kaybedilir. Böylece $k=1$.
* $k>w$ için her parça kendi ötelemesinden ayrı kalır. Dolayısıyla $|l-s|\le2$. Şimdi $r=p-2k$ alalım. $0<r\le g$ olduğundan $rd$ adımının kaybı en az $\min(r,l)+\min(r,s)$ olur. İki kere $kd$ adımı atıldığından bu sayı en çok dörttür. $r\le2$ çıkar. $p$ tek olduğuna göre $r=1$'dir. Oysa $kd$ yönünde de iki boşluğun her biri en az ikidir. Bu yönde iki adım atınca en az üç eleman kaybolur ve $2kd=-d$ ile çelişir.

İlgili Lean sonuçları **Ouyang.blocks_of_two**, **Ouyang.spaced_blocks** ve **Ouyang.unique_two_direction**.

## 11. Daha kuvvetli büyüme

Olası bir engelde $n\ge8$ ve $|Q|\ge3$ için

$$|B+Q|\ge\min(p-3,n+|Q|+1)$$

sonucunu kullanacağız. Bu, [Hamidoune ve Rødseth'in ters toplam kümesi teoreminin](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/92/3/111847/an-inverse-theorem-mod-p) burada gereken özel sonucudur. İspatta aynı makaledeki Davenport dönüşümünden yararlanıyoruz. Lean dosyaları dışarıdaki bir teoremi aksiyom olarak eklemez.

Sonuç yanlışsa en küçük $Q$'yu seçelim. $q=|Q|$ ve $D=B+Q$ yazalım. $|D|\le n+q$, $|D|\le p-4$ olur. Bir $u\in Q$ için $Z=(D+Q)\setminus(D+u)$ olsun. $|Z|\ge\min(4,q)$ olmalıdır. Aksi durumda Cauchy–Davenport eşitliği oluşur, $q\le4$ ve $|D+Q|\le p-2$ olur. Vosper o zaman $Q$'nun bir dizi olmasını gerektirir. Böyle bir dizinin önce iki, sonra üç ardışık terimini almak $B$'nin iki parçalı olup boşluklardan birinin uzunluğunun en fazla bir olmasını gerektirir. Bu adım **Ouyang.no_progression_partner** içinde ayrıntılıdır.

Her $z\in Z$ için $C_z=\{v\in Q:z-v\notin D\}$, $u$'yu içeren bir özaltkümedir. $B+C_z$ ile $z-(Q\setminus C_z)$ ayrık olup $D$ içinde kalırlar. Böylece $|B+C_z|\le n+|C_z|$ çıkar. Minimaliteden $|C_z|\le2$. Özellikle $v\in C_z$ ise $\lambda_B(v-u)\le2$.

$N_u=\{v\in Q:\lambda_B(v-u)\le2\}$ dersek $Z-(Q\setminus N_u)\subseteq D\setminus(B+u)$. Cauchy–Davenport'tan $|N_u|\ge\min(3,q-1)$ gelir. Bu, her noktanın en az bir komşusu olduğunu söyler. Bölüm 10'dan bütün komşu farkları aynı $\pm d$ biçimindedir. $u-d\notin Q$ olan bir $u$ seçebiliriz. Bu noktada en fazla iki elemanlı $N_u$ bulunduğundan $q=3$ çıkar. Her biri en az bir komşuya sahip bu üç nokta ardışık olmalıdır. Bu son dizi de çelişki verir.

Lean'de **Ouyang.keep_growth**, **Ouyang.near_lower**, **Ouyang.no_narrow_partner** ve **Ouyang.strong_growth** bu adımları doğrular.

## 12. Sekiz satır

$H_i$'nin büyüklüğüne $h_i$ diyelim. $L_i$ içinde yer alan sıfır dışı farkların $B$ üstündeki toplam sıralı temsil sayısı $M_i$ olsun. Bölüm 10'a göre en fazla iki yön $n-2$ kez görülebilir. Diğerleri en fazla $n-3$ kez görülür. Dolayısıyla $M_i\le(n-3)q_i+2$. Bölüm 11'den, $q_i>0$ için

$$h_{i+1}\ge\min(p-3,n+q_i+2).$$

$n=8$ için $p\ge29$ ve $8\le x\le16$ olur. $q_i=0$ ise $M_i=0$ ve $h_{i+1}\ge8$. Diğer durumda $h_{i+1}\ge12$ ve $M_i+8\le5(h_{i+1}-8)$. Bu son eşitsizlik, üst sınır $p-3$ devreye girdiğinde de $M_i\le64$ sayesinde geçerlidir.

Bölüm 6'nın sayımında $r=5$ için $\sum_{i=1}^5 M_i\ge 80j-(x+4)j(j+1)$ bulunur. $j=2$ alındığında $q_5>0$ elde edilir. $x\le13$ iken aynı alt sınır $56$'yı aşar. Bu yüzden bir çiftin en az iki ortak boşluğu vardır ve $q_4>0$ olur. $x=8$ durumunda $j=3$, $\sum M_i\ge96$ verir. İlk altı pozitif katmana ait $P=\sum_{i=1}^6 h_i$ sayısı böylece $5P\ge240+96+16=352$, yani $P\ge71$ koşulunu sağlar. $B-B\subseteq L_6$ ve $|B-B|\ge17$ ile $q_6\ge16$. Bu yüzden yedinci katman en az $26$ elemanlıdır. Toplam en az $97$ olurken $xd=96$ olması gerekir.

Kalan $9\le x\le16$ için $5P+6(x+4)\ge408$, $h_7\ge26$, ayrıca $x\le13$ ise $h_{11}\ge28$, $x\ge14$ ise $h_{13}\ge37$ kullanılır. Sıralı katmanların toplamı her durumda $xd$'yi aşar. Son iki alt sınır $H_i+B-B\subseteq H_{i+6}$ bağıntısından gelir. Lean'de **Ouyang.detailed_upper**, **Ouyang.strong_layer_mass** ve **Ouyang.at_most_eight_rows** bu hesabı doğrular.

## 13. Birden fazla yasak hücre

Aynı sayım daha genel bir sonuç verir. $r\ge1$, $n=|B|\ge1$, $x=|X|$, $y=|Y|$, $n\le\min(x,y)$ ve $g(b)=|(X+b)\cap Y|\le r$ bütün $b\in B$ için sağlansın. O zaman

$$x+y+n\le p+5r.$$

Nitekim işaretleri ters çevirip $X,Y$'yi değiştirerek $x\le y$ alabiliriz. $\sigma=x+y+n-p>5r$ varsayalım. $c=\max g$ için $xy\le nr+(p-n)c$ ve $n\le x\le y$ birlikte $2c>x$ verir. Ayrıca $2x\ge\sigma>5r$ olduğundan $c>r$.

Bölüm 9'da $F(z)=(c-z)(x+r-z)$, $W(u)=(c-r-\lambda_Y(u))_+r_X(u)$ ve $L=y+r-c$ seçelim. Aynı eşik sayımı geçerlidir. $B$ üzerinde $F(g)\ge(c-r)x$ vardır. İkinci momentin sadeleşmesi bu kez

$$\sigma c(x+r)+r(y-x)(x-c)+rx\le (2r+1)cx+nr(c+x)$$

verir. $nr(c+x)\le3rxc$ ve sol taraftaki ek terimler negatif olmadığından $\sigma\ge5r+1$ olamaz. **Ouyang.bounded_hits** bu genellemeyi kanıtlar.

Bir uygulama olarak bir engelde $d\in B-B$ alalım. $U=X\cup(X+d)$ ve $C=\{b\in B:b+d\in B\}$ için $|C|=n-\lambda_B(d)>0$ ve her $b\in C$ için $|(U+b)\cap Y|\le2$. Yeni sonucu $r=2$ ile uygulayıp $x+y+n=p+4$ eşitliğini kullanınca

$$\lambda_X(d)\le\lambda_B(d)+6,\qquad \lambda_Y(d)\le\lambda_B(d)+6$$

elde edilir. **Ouyang.obstruction_shift** her iki yönü doğrular.

## 14. Küçük toplamdan az kayıplı bir yön elde etmek

Aşağıdaki yardımcı sonuçta $t$ negatif olmayan bir tamsayıdır. En az iki elemanlı bir $Q$ için hem $|B+Q|\le p-2$ hem de $|B+Q|\le n+|Q|+t$ geçerliyse, bir $d\ne0$ için $\lambda_B(d)\le 2t+3$ olur.

Böyle bir $Q$'nun en küçük boyutlusunu seçelim ve $D'=B+Q$, $q=|Q|$ diyelim. $-(D')^c$ de uygundur, çünkü $B-(D')^c$ ile $-Q$ ayrıktır. Dolayısıyla $|D'|+q\le p$. Bir $u\in Q$ için $Z=(D'+Q)\setminus(D'+u)$ alalım. Cauchy–Davenport'tan $|Z|\ge q-1$ çıkar. Bölüm 11'deki $C_z$ burada her $z\in Z$ için tam $\{u\}$ olur. İkinci bir nokta olsaydı uygun bir özaltküme elde edilirdi.

Böylece $Z-(Q\setminus\{u\})\subseteq D'\setminus(B+u)$. Solda en az $|Z|+q-2$, sağda en çok $q+t$ eleman vardır. Dolayısıyla $q\le t+3$. $Q$ içinden iki ayrı eleman seçerek $n+\lambda_B(d)\le n+q+t$ elde ederiz. **Ouyang.partner_size**, **Ouyang.direction_of_partner** ve **Ouyang.growth_of_no_direction** bu hesabı doğrular.

## 15. Ortak bir altkümenin iki ötelemesi

Bir engel bulunduğunu ve $x\ge4096$ olduğunu varsayalım. Ruzsa üçgen eşitsizliğine göre $n|X-X|\le|X+B|^2$. Bölüm 2'den $|X+B|\le x+2n-4$. $n\le x\le3n$ ile $|X-X|\le9x$ çıkar. $g(z)=c$ için $Z=X\cap(Y-z)$ alalım. $Z$'deki sıralı farklı eleman çiftlerinin sayısı $c(c-1)\ge x^2/4$ olur. Dolayısıyla bir $d\ne0$ için $C=Z\cap(Z-d)$ kümesinin boyutu $m'\ge x/36$ olur. Hem $X$ hem $Y$, $C$'nin en az iki farklı ötelemesini içerir.

$U_i=\{u:|(C+u)\cap X|\ge i\}$ ve $V_j=\{v:|(C+v)\cap Y|\ge j\}$ tanımlayalım. $2\le i\le m'$ ve $j=m'+2-i$ için $(B+U_i)\cap V_j=\varnothing$. Aksi halde bir $b\in B$ ve $u\in U_i$ için $C$ içinden en az iki farklı $a$ hem $a+u\in X$ hem $a+u+b\in Y$ koşullarını sağlardı.

Her $d\ne0$ için $\lambda_B(d)\ge746$ olsaydı, Bölüm 14'te $t=371$ alarak $n+372+|U_i|+|V_j|\le p$ bulurduk. Burada iki katmanın da boyutu en az ikidir. $i$ üzerinden topladığımızda $\sum_{i=2}^{m'}|U_i|=m'x-|X-C|$ ve diğer taraf için aynı eşitlik kullanılır. Sonuç

$$376(m'-1)\le |X-C|+|Y-C|-x-y\le 9x+p-x-y\le10x$$

olur. Bu, $m'\ge x/36$ ve $x\ge4096$ ile çelişir. Böylece $\lambda_B(d)\le745$ olan bir $d\ne0$ bulunur. **Ouyang.small_difference**, **Ouyang.common_twice**, **Ouyang.opposite_layers** ve **Ouyang.bounded_direction** ilgili Lean sonuçlarıdır.

## 16. İkinci momentteki ek kazanç

Her $|Q|\ge3$ için $|B+Q|\ge\min(p-q,n+|Q|+k-1)$ olsun. $B$ dışında $g\le a$ sağlayan en az $k$ nokta ve $g\ge b>1$ sağlayan en az $q+1$ nokta varsa Bölüm 9'daki eşitsizlik

$$k(F(a)-F(b))_++x+4c+(x-n)c+(y-x)(x-c)\le nx$$

biçiminde güçlenir. Gerçekten $F(b)\le h<F(a)$ eşiği için $U=\{u\ne0:W(u)>h\}$ ve $V=\{v\notin B:F(g(v))>h\}$ alalım. $U$ boşsa $|V|\ge k$ zaten sağlanır. Diğer durumda $U$ işaret değiştirmeye göre simetriktir ve $p$ tektir. Dolayısıyla $Q=U\cup\{0\}$ en az üç elemanlıdır. $B+Q$ kümesi $B\cup V$ içinde kalır ve en az $q+1$ noktayı dışarıda bırakır. O hâlde $|V|\ge|U|+k$ olur. Diğer eşiklerde önceki sayım geçerlidir.

Sıfır dışı bir $d$ için $k\le\lambda_B(d)$ ve $\lambda_X(d)\le s$ olsun. $B+d$ içinde $B$ dışında kalan noktalarda $g\le1+s$. Ayrıca $g(z)=c$ ise $z,z\pm d,\ldots,z\pm jd$ üzerinde $g\ge c-js$ olur. $j\ge1$, $q\le2j$, $p\ge q+1$ ve $c-js>1$ olduğunda yukarıdaki eşitsizlikten

$$k(c-1-s-js)_+<n$$

çıkar. Burada $F(1+s)-F(c-js)\ge x(c-1-s-js)$ kullanılır. Lean'de **Ouyang.extra_weight**, **Ouyang.bonus_bound**, **Ouyang.near_peak** ve **Ouyang.slow_bound** bu adımları doğrular.

## 17. Mutlak büyüklük sınırı

$\lambda_B(d)$ değerinin sıfır dışı kaydırmalardaki en küçüğü $r$ olsun. $x\ge4096$ varsayımı altında Bölüm 15'ten $r\le745$. $x\le3n-8$ ve $r<n$ olduğundan Bölüm 13'teki öteleme sınırı geçerlidir.

* $16\le r\le745$ için Bölüm 14 ile $k=8$, $q=1$ alabiliriz. $s=751$, $j=1$ kullanarak $8(c-1503)_+<n$ buluruz. $2c\ge x+2$ ve $n\le x$ ile çelişir.
* $6\le r\le15$ için $k=3$, $q=1$, $s=21$, $j=1$ alırız. Bu kez $3(c-43)_+<n$ yine çelişki verir.
* $2\le r\le5$ için Bölüm 11'den $k=2$, $q=3$ ile $s=11$, $j=2$ alırız. Sonuç $2c\le n+68$ olur. Her $i\le160$ için $B$'yi $0,\pm d,\ldots,\pm id$ kadar öteleyince en az $n+2i$ noktada $g\le1+11i$ elde edilir. Bu bilgiyi $\sum g=xy$ ile birleştirince
  $$xy+(n+320)c\le pc+n+320+11\cdot160\cdot161$$
  gerekir. $2c\le x+68$, $y\ge x\ge4096$ ve $p=x+y+n-4$ yazılınca bu olanaksızdır.
* $r=1$ durumu Bölüm 3’te dışlanmıştı.

Böylece her engel için $9\le n\le x<4096$ kanıtlanmıştır. Bu sonuç her asal için geçerlidir. **Ouyang.peak_mass**, **Ouyang.no_small_shift**, **Ouyang.absolute_obstruction** ve **Ouyang.many_rows_bound** bu sonuçları verir.

## 18. Asal sayıyı da sınırlamak

$X$ ve $B$'de birer başlangıç noktası $x_0,b_0$ seçelim. Her $u\in\mathbb F_p$ için $u(X-x_0)$ ve $u(B-b_0)$ elemanlarının $[0,p)$ aralığında hangi çeyrekte yer aldığını kaydedelim. Sabit iki sıfır atıldığında en fazla $4^{x+n-2}$ kayıt vardır. $p>4^{x+n-2}$ ise iki farklı $u,v$ aynı kaydı verir.

$t=\lfloor(p-1)/4\rfloor$ olmak üzere $(a-x_0)(u-v)+t$ ve $(b-b_0)(u-v)+t$ kalıntılarının temsilcileri $[0,2t]$ içindedir. Bu iki temsilcinin toplamı $4t<p$ nedeniyle modüler indirgeme gerektirmez. Her iki ağırlık da birebirdir. Bölüm 3’teki yol, her satırda bir sütun silinse bile en az $x+n-3$ toplam verir. Oysa hepsi $D$ içinde kalmak zorundadır ve $|D|=x+n-4$.

Dolayısıyla bir karşı örnek varsa $p\le4^{x+n-2}\le4^{8188}$. **Ouyang.simultaneous_cut**, **Ouyang.prime_bound** ve **Ouyang.finite_obstruction** bu sonlu indirgemeyi ispatlar. Bölüm 33’te bu üst sınır 251’e iner. Geriye kalan asalları Bölüm 34–42’de ele alıyoruz.

## 19. Küçük tarafın en az yarısını koruyan bir kaydırma

Bir engelde $\lambda_X(u)\le x/2$ sağlayan bir $u\ne0$ vardır. Bölüm 6'daki $V_b$ kümeleri için $M=\sum_{b,c\in B}|V_b\cap V_c|$ ve $r=n-3$ yazalım. $4t^2\ge4nt-n^2$ eşitsizliğini konum başına uygulamak

$$4M\ge4n^2r-dn^2$$

verir. Bütün sıfır dışı kaydırmalar $2\lambda_X\ge x+1$ sağlasaydı köşegen dışındaki bir kesişim için $4|V_b\cap V_c|\le4(r+1)-2x-2$ olurdu. Böylece

$$4M\le4nr+n(n-1)(4(r+1)-2x-2).$$

Alt sınır eksi üst sınır $n((x-n)(n-2)+2)>0$ olduğundan bu olanaksızdır. **Ouyang.mass_quadratic** ve **Ouyang.half_shift** sayımı doğrular.

## 20. Tam kesişimlerden gelen 33 sınırı

$g(z)\ne x$ ise $z\in D-X$. Dolayısıyla $p\ge xd+4$ ise $g=x$ sağlayan en az dört nokta vardır. $k\le\lambda_B(u)$, $s\ge\lambda_X(u)$, $q\le3$ ve Bölüm 16'nın büyüme koşulu altında $a=1+s$, $b=c=x$ alınabilir. Böylece

$$k(x-1-s)_+(x-s)_++5x\le x^2$$

gerekir. En küçük sıfır dışı $\lambda_B$ değerini $r$ ile gösterelim.

* $r\le5$ ise $k=2$, $s=11$ alınır. $x\ge34$ için sol taraf sağ tarafı aşar.
* $6\le r\le7$ ise $k=3$, $s=13$ aynı sonucu verir.
* $r\ge8$ ise $k=4$ alırız. Bölüm 19'daki $s\le x/2$ kullanıldığında sol taraf en az $x(x-2)+5x$ olur.

Özellikle $x\ge34$ ise $p\le x(x+n-4)+3$ zorunludur. **Ouyang.full_peaks**, **Ouyang.peak_gain** ve **Ouyang.flat_side** bu sonucu ispatlar.

## 21. Küçük çarpan ve parça başları

$q=|Q|\ge1$, $k\ge2$ ve $k^{q-1}<p$ olsun. $Q$ kümesinde $q-1$ başlangıç farkını Bölüm 18'deki gibi, bu kez $k$ bölmeyle renklendirelim. Verilmiş $d\ne0$ adımına göre koordinatları $d$'ye bölüp çarpan olarak $0,\dots,k^{q-1}$ sayılarını deneyelim. Aynı kayıt iki kez çıkar. Farkları olan $1\le t\le k^{q-1}<p$ için $te=d$ olacak biçimde $e$ seçersek, $Q$ bu yeni adımla indisleri $[0,2\lfloor(p-1)/k\rfloor]$ içinde olan bir diziye sığar.

Böyle bir dizinin son indisi $L$ ise $|B|L<p$ koşulu, $B$ ve $Q$ için Bölüm 8'deki kesimi garanti eder. Özellikle $p>(2n)^{q-1}$ olduğunda $k=2n$ yeterlidir. Toplamlar bu şekilde sıralanabildiğinde en küçük toplamın tek bir gösterimi vardır. O toplamı veren $Q$ elemanını çıkarınca toplam kümesinin boyutu en az bir azalır. Bu nedenle Bölüm 14'teki en küçük ortak, bu koşul altında iki elemanlıdır. **Ouyang.small_multiplier**, **Ouyang.short_progression**, **Ouyang.short_rectifiable** ve **Ouyang.sum_shrinks** bu sonuçları doğrular.

$B$'nin $d$ adımında $r=\lambda_B(d)$ parçası varsa $Q$ olarak yalnızca parça başlarını seçebiliriz. Bu durumda $B$ için $L=2\lfloor(p-1)/k\rfloor+nk^{r-1}$ yeterlidir. Ayrıca $s=\lambda_X(d)$ ise kesim için $sL+xt<p$ yeterli olur. Gerçekten her $z=a+u+ie$ toplamının $a\in X$ ve $0\le i<L$ gösterimleri arasından $i$'si en büyüğünü seçelim. Ya $a-d\notin X$ olur ya da $i+t\ge L$ gerekir. İlk durum en çok $sL$, ikinci durum en çok $xt$ toplam verir. **Ouyang.compress_starts** ve **Ouyang.cut_by_window** bu sayımı doğrular.

## 22. Daha küçük toplam ortakları

Bölüm 14'teki en küçük $Q$ için ayrıca her $|U|\ge2$ kümesinin $|B+U|\ge\min(p-1,n+|U|+t)$ sağladığını varsayalım. Bu durumda $|B+Q|=n+q+t$. $Q$ ve $Q+d$ en az iki noktada kesişirse, birleşimleri $U$ ile kesişimleri $V$ için
$$|B+U|+|B+V|\le 2|B+Q|$$
olur. $|U|\le2q-2$ ve $n+2q+t\le p$ olduğundan alt sınır $|B+V|\le n+|V|+t$ gerektirir. $d\ne0$ iken $|V|<q$ olması minimaliteyle çelişir.

Bunun sonucunda $Q$ ve altkümeleri üç terimli aritmetik dizi içermez. $q\ge4$ ve $n+2q+t+1\le p$ olsun. Bölüm 14'teki $Z$ kümesinin boyutu Vosper ile en az $q$ olur. İkinci kez Vosper uygulayınca $|Z-(Q\setminus\{u\})|\ge2q-1$ çıkar. O hâlde $2q-1\le q+t$ ve $q\le t+1$ gerekir.

Özellikle $t\in\{1,2\}$ ve $p\ge3n$, $n\ge9$ için, Bölüm 14'teki $q\le t+3$ ile birlikte en küçük ortağın en fazla üç elemanı kalabilir. $p>(2n)^2$ ise Bölüm 21 bu sayıyı ikiye indirir. Dolayısıyla $r\ge4$ için $k=3$ ve $r\ge5$ için $k=4$ büyüme payları geçerlidir. Büyük asal koşulu olmadan da $r\ge5$ için $k=3$ ve $r\ge6$ için $k=4$ kullanılabilir. **Ouyang.sparse_partner**, **Ouyang.sparse_partner_size**, **Ouyang.growth_three** ve **Ouyang.growth_four** bu adımları doğrular.

## 23. Uzak asal sayıları dışlamak

$x\ge64$ ve $p\ge16x$ varsayalım. $b=\lceil7x/8\rceil$ olsun. En az dört kaydırmada $g\ge b$ olmalıdır. Aksi halde $\sum g=xy$ ve $8y>7p+3$ ile çelişiriz. Maksimum $c\ge b$ olduğundan, $1+s\le b$ için Bölüm 16'nın ağırlık farkı en az $(b-1-s)(x-s)$ olur. Böylece

$$k(b-1-s)(x-s)<x^2$$

zorunludur. $r\le5$ iken $(k,s)=(2,11)$, $6\le r\le15$ iken $(k,s)=(3,21)$ ile bu olanaksızdır. $r\ge16$ için $k=8$ ve Bölüm 19'un $s\le x/2$ sınırı da çelişki verir. Sonuç **Ouyang.proportional_limit** içinde $x\ge64\Rightarrow p<16x$ olarak kayıtlıdır.

$x\le63$ ve $p\ge49152$ ise Bölüm 20 gereği $x\le33$. $r\ge5$ ise Bölüm 22'den $k=4$ alarak Bölüm 19 ile hemen çelişki elde ederiz. $r\le4$ için $r=\lambda_B(d)$ ve $s=\lambda_X(d)$ olsun. Bölüm 13'ün iki yasaklı dönüşümünde yeni küçük taraf $x+s$, yeni satır sayısı $n-r$ olur. Bu yeni tarafta da tam kesişim vardır. Bölüm 13'teki moment hesabında $c=x+s$ kullanılırsa

$$(4+s)(x+s+2)+2+4r\le r(x+s+2)+5(x+s)+4n$$

çıkar. $r=4$ iken Bölüm 20'nin $k=3$ eşitsizliği Bölüm 19 ile $x\ge14$ verir. Son görüntülenen eşitsizlik önce $s\le7$ gerektirir. Bölüm 20'den $x\le14$ gelir. Tekrar aynı iki eşitsizlik $s\le6$ ve $x<14$ gerektirir. $r\le3$ ise $k=2$ kullanılarak sırasıyla $s\le6$, $x\le15$, $s\le5$, $x\le12$ çıkar. Bölüm 21'de $k=15$ bölme seçilirse $t\le225$ ve $sL+xt\le10\lfloor(p-1)/15\rfloor+16200<p$. Bu da toplamların sıralanabildiği durumdur.

**Ouyang.flat_shift**, **Ouyang.no_flat_small** ve **Ouyang.sixteen_bit_obstruction** sonuçları birlikte her engel için $9\le n\le x<4096$ ve $p<65536$ verir. Bu sınır hesaplanırken dışarıda çalıştırılan arama sonuçları kullanılmamıştır.

## 24. Az kayıplı iki adım arasında kısa bir bağıntı

$B$ üzerinde sıfırdan farklı $a,b$ adımlarının kayıpları sırasıyla $s,t$ olsun. Tek asal $p$ için
$$st<\min(n,p-n)\quad\Longrightarrow\quad ia=jb\text{ olacak şekilde }0<|i|\le t,\;0<|j|\le s$$
sağlanır. Son eşitlik sonlu cisimdedir. İspatın ayrıntıları **Ouyang.box_spans**, **Ouyang.height_function**, **Ouyang.boundary_height**, **Ouyang.flux_area** ve **Ouyang.short_relation** dosya içi sonuçlarında yer alır.

$\delta_a(z)=1_B(z)-1_B(z-a)$ tanımlayalım. $\delta_a(z)=1$ ise $z$'den $z+b$'ye, $-1$ ise ters yönde bir ok çizelim. $\delta_b$ için aynı işlemi $a$ doğrultusunda ve işaretleri ters alarak yapalım. Bir yolun yatay ve düşey adımlarını tamsayılarda izleyelim. Yukarıdaki kısa bağıntı yoksa herhangi bir yolun yatay açıklığı en fazla $t$, düşey açıklığı en fazla $s$ olur. Gerçekten, sınırlardan birini ilk aşan yol parçasında, aynı yönde farklı seviyeleri ilk kez geçen adımlar incelenir. İlgili işarete sahip başlangıç noktalarının sayısı aşıldığından ikisi aynı kalıntıya denk gelir. Bu iki noktaya kadar gerçekleşen yer değiştirmelerin farkı yasaklanan bağıntıyı verir. Tek katsayısı sıfır olan bir bağıntı da iki üst sınır $p$'den küçük olduğu için mümkün değildir.

$F(z)$, $z$'de sonlanan yolların en büyük düşey yer değiştirmesi olsun. Uzunluğu sıfır olan yol da kullanıldığından $0\le F\le s$. Her $H$ için farkların yer değiştirmesiyle
$$\sum_z\delta_a(z)(H(z+b)-H(z))=\sum_z\delta_b(z)(H(z+a)-H(z))$$
elde edilir. $H=F$ için soldaki toplam en az sıfır, sağdaki en çok sıfırdır. İlgili her okta eşitlik gerekir. Böylece $\delta_a(z)\ne0$ iken $F(z+b)=F(z)+1$, $\delta_b(z)\ne0$ iken $F(z+a)=F(z)$ bulunur.

Şimdi sonlu cisimde $H(z)=2zF(z)-bF(z)(F(z)+1)$ seçelim. Soldan $-2an$, sağdan $2a\sum_z\delta_b(z) F(z)$ gelir. Demek ki $n+\sum_z\delta_b(z)F(z)$ sayısı $p$'nin katıdır. Son toplam $-st$ ile $st$ arasında olduğundan bu sayı kesin olarak sıfır ile $p$ arasında kalır. Bu bir çelişkidir.

## 25. Uç noktalar ve iki boşluk

Bir $d\ne0$ alalım. $r=\lambda_B(d)$, $s=\lambda_A(d)$, $t=\lambda_T(d)$ yazalım. Bir satırda $T$'ye isabet eden toplam varsa sütunu $f(b)$ olarak gösterelim. İsabet yoksa $f(b)$ serbest seçilebilir. Farklı isabet sütunlarıyla farklı isabet toplamlarının sayısı birlikte
$$|A\cap(T-B)|+|T\cap(A+B)|\le n+r+t$$
ile sınırlıdır. $W=\{b\in B:b-d\in B,\ f(b-d)=f(b)\}$ olsun. Her sütun değeri, o değeri alan bir parçanın başında da bulunur. Böylece ilk terim en fazla $n-|W|$ olur. Bir isabet toplamı $y$ için $y-d\in T$ ve $b-d\in B$ ise, bir önceki satır aynı sütunu yasaklamak zorundadır. İkinci terim en fazla $|W|+r+t$ olur.

$B$ kümesi $u\in B$ ile başlayan ve en fazla $h$ boşluk içeren bir dizide bulunsun. Tam dizi ile $A$'nın toplamı bütün kalıntıları kapsar. Aksi hâlde Bölüm 8 ile sıralama elde edilirdi. $A+B$'de eksik olan bir kalıntının tam diziyle ilk gösteriminde, dizi terimi bir boşluktadır ve sütun bir parçanın sonundadır. Dolayısıyla en fazla $sh$ kalıntı eksiktir. Aynı argüman $-T$ için de geçerlidir.
$$m+|T|\le n+r+t+(s+t)h.$$
$r\le h+1$, $s,t\le r+6$ ve $m+|T|\ge 2n+4$ kullanılırsa $n\le2h^2+16h+4$ çıkar. Bu hesapta $r\ge n$ ise doğrudan $n\le h+1$ yeterlidir. Özellikle $n\ge45$ iken iki boşluklu bir dizi olamaz. Lean sonuçları **Ouyang.endpoint_bound**, **Ouyang.Within.missing**, **Ouyang.hole_budget** ve **Ouyang.few_holes_bound**.

## 26. Ardışık katmanların azalması

[Hamidoune, Serra ve Zémor'un kritik çiftler üzerine çalışmasındaki](https://arxiv.org/pdf/math/0507561#page=6) 7. teoremde kullanılan katman yöntemini uyguluyoruz. Bölüm 14'teki en küçük $Q$ kümesini $0\in Q$ olacak şekilde öteleyelim. $N_i=(B+iQ)\setminus(B+(i-1)Q)$ olsun. Davenport dönüşümü önce $N_2-(Q\setminus\{0\})\subseteq N_1$ verir. Bu özellik sonraki bütün katmanlara geçer. Bir sonraki katmanın bir elemanından bir adım geri geldikten sonra eski kapsama uygulanır ve aynı adım tekrar eklenir.

$q=|Q|\ge3$ ise her boş olmayan sonraki katmanın büyüklüğü Cauchy–Davenport ile en az $q-2$ azalır. İlk katman en fazla $k=q+t$ elemanlıdır. Sonuç olarak
$$2(p-n)\le k(k+1),\qquad 2s(p-n)\le(k+s)^2\quad(1\le s\le q-2).$$
İkinci sınır için ilk adımda en fazla $k$ eklenir, kalan üst sınıra $k-s$ ile devam edilir. $k<s$ ise Cauchy–Davenport ilk adımda bütün cisme ulaşıldığını gösterir.

Bölüm 22 ile birlikte bu, $n\ge9$ ve $p\ge3n$ için $r\ge4$ iken $k=3$, $r\ge5$ iken $k=4$ büyüme paylarını büyük asal koşuluna gerek duymadan verir. İlk sonuç için $B\ne\varnothing$ ve $p\ge n+11$, ikinci sonuç için $B\ne\varnothing$ ve $p\ge n+16$ yeterlidir. Nitekim $q=3$ olursa sırasıyla $2(p-n)\le20$ veya $2(p-n)\le30$ gerekirdi. Burada ve aşağıda büyüme payı $k$, $|B+U|\ge\min(p-1,n+|U|+k-1)$ anlamında kullanılıyor. Ayrıca $0\le t\le23$, $p-n\ge123$, $r\ge t+7$ ise her $|U|\ge2$ için $k=t+2$ alınabilir. Aksine bir ortak için $7\le q\le t+3$ gerekir. $s=q-2$ ile $5\le s\le24$ ve $246s\le(2s+25)^2$ elde edilir. Oysa $(s-5)(24-s)\ge0$ eşitsizliği bunun tersini verir. **Ouyang.Peels.capacity**, **Ouyang.exact_three**, **Ouyang.exact_four**, **Ouyang.Peels.scaled**, **Ouyang.scaled_growth** bu sonuçları kanıtlar.

## 27. Dört veya daha çok öteleme için güçlü sınır

Burada $n\ge65$ ve $|Q|\ge4$ için
$$|B+Q|\ge\min(p-3,n+|Q|+2)$$
sonucunu bir engelin zorunlu koşulu olarak ispatlıyoruz. Bu argümanda, [Hamidoune, Serra ve Zémor](https://arxiv.org/pdf/math/0507561) tarafından incelenen, toplamı küçük yardımcı kümelerin en küçüğünü seçme yönteminden yararlanıyoruz. Sonlu hesapları ve aralığa geçişi ayrıca ispatlıyoruz.

Sonuç yanlışsa ihlal eden en küçük $Q$ seçilsin. Bölüm 11'den $|B+Q|=n+q+1$. Negatif tümleyen de aynı koşulları sağladığından $n+2q+1\le p$. Bölüm 22'deki birleşim ve kesişim hesabını, bu kez kesişim en az dört elemanlıysa uygulayabiliriz. Dolayısıyla her $d\ne0$ için $|Q\cap(Q+d)|\le3$. Hem $n+11\le p$ hem $q+11\le p$ olduğu için Bölüm 26'daki $k=3$ sonucunu $Q$ ile $B$ yer değiştirince de kullanabiliriz. Her iki kümede kaybı en fazla üç olan birer yön vardır. Özellikle $q\le6$. $Q$'daki her $u,v$ çifti için $\lambda_B(u-v)\le q+1$ olur. Bunlar **Ouyang.four_sparse**, **Ouyang.four_size** ve **Ouyang.FourPartner.loss_le** içinde doğrulanır.

### Kısa bir diziye yerleştirme

$r_d=\lambda_B(d)\le3$, $d\ne0$, $K=q+1\le7$ ve $6e=d$ olsun. Bölüm 24 ile her $Q$ farkı $i d/j$ biçiminde olup $|i|\le K$ ve $1\le j\le3$ olur. $e$ biriminde her birinin tamsayı temsilcisi ya $6$'nın katıdır, ya $3$'ün katı olup mutlak değeri en çok $3K$'dır ya da $2$'nin katı olup mutlak değeri en çok $2K$'dır. Tümü $[-6K,6K]$ aralığındadır. Sabit bir başlangıca göre temsilciler seçilince aralarındaki farklar da bu özellikleri sağlar. Nitekim $18K<p$ olduğundan karşılaştırılan temsilciler arasında sıfır dışı $p$ katı yoktur.

Bir fark tek sayıysa bütün farklar üçün katıdır. Gerçekten, tek farkın iki ucundan herhangi bir diğer noktaya olan farklardan biri tektir. Tüm farklar altının katıysa altıyı, bunun dışındaki tamamen çift durumda ikiyi ortak bölen seçeriz. Böylece $Q$'yu, iki ucu da kullanılan $0,\dots,L$ aralığına, adımı $a$ ve $ta=d$ olmak üzere $1\le t\le3$, $L\le tK$ ile yerleştiririz. $a=d$ değilse, uygun tek veya üçe bölünmeyen farktan en yakın $d$ katı çıkarılarak $\pm a$ elde edilir. Kullanılan katsayı en fazla üçtür. Üçgen eşitsizliğinden $\lambda_B(a)\le K+9$ gelir. **Ouyang.sixth_lift**, **Ouyang.choose_scale**, **Ouyang.four_enclosed** bu geçişi ispatlar.

### Kesim ve aralık içindeki boşluklar

Eğer $B$ içinde $a$ adımıyla $L$ ardışık terim yoksa, her $b\in B$ için dizideki ilk boş indise bakabiliriz. İndis $t$'den küçükse tek adım, büyük veya eşitse $t$ adım geri gideriz. Böylece
$$n\le (t-1)\lambda_B(a)+(L-t)_+\lambda_B(ta).$$
Tümleyen için de aynı ifade geçerlidir. $p-n\ge130$ ve sağ taraf en çok $2\cdot16+21\cdot3=95$ olduğundan uzun bir boş aralık vardır. Bu aralık toplamları sıralamaya izin verir. $q\ge5$ olsaydı Bölüm 21 ile bir uç terimi silip daha küçük bir yardımcı küme bulurduk. Dolayısıyla $q=4$. Şimdi sağ taraf en çok $2\cdot14+12\cdot3=64$ olduğundan dolu bir aralık da vardır.

Boş aralıkta kesip iki kümenin ilk elemanlarını ayrı ayrı sıfıra öteleyelim. Doğal sayılardaki iki küme $U\subseteq[0,M]$, $V\subseteq[0,L]$ olsun. İki uç da ilgili kümededir, $M+L<p$ ve $[j,j+L)\subseteq U$ olur. $0,L\in V$ nedeniyle $[j,j+2L)\subseteq U+V$. Bir eksik toplam $s$ ya solda bir $s$ boşluğuna ya da sağda bir $s-L$ boşluğuna karşılık gelir. Bu ilişki birebirdir.

$U$ içinde üç veya daha çok boşluk olduğunu varsayalım. Sol boşluklara soldan, sağ boşluklara sağdan uzaklığını verip en küçük ağırlıklı üç boşluğu seçelim. Seçilen bir sol boşluğa karşılık gelen $s$ eksikse $i\in V$, $i\le s$ için $s-i$ de seçilmiş bir boşluktur. Dolayısıyla $s<L$ ve $s\notin V$ olmalıdır. Sağda benzer şekilde $s>M$ ve $s-M\notin V$. Bir sol ve bir sağ eksik toplam aynı $V$ boşluğuna gidemez. Aynı $z$'ye gitselerdi $i\le z$ için solda ve $i>z$ için sağda olmak üzere $V$'nin dört elemanına karşılık dört ayrı seçilmiş boşluk gerekirdi. Böylece
$$|[0,M+L]\setminus(U+V)|\le |[0,M]\setminus U|-3+|[0,L]\setminus V|.$$
Bu da $|U+V|\ge n+6$ verir. Oysa $|U+V|\le n+5$. Demek ki $B$ en fazla iki boşluklu bir dizide bulunur. Bölüm 25 bunu dışlar. Lean sonuçları **Ouyang.four_atom_block**, **Ouyang.few_integer_holes**, **Ouyang.near_run_of_atom** ve **Ouyang.wide_growth**.

## 28. Bir tepe çevresinde en çok 29 kayıplı yön

$x\ge70$ olsun. Bütün sıfır dışı yönlerin $\lambda_B\ge30$ sağladığını varsayalım. Bölüm 26'dan $t=23$ ve büyüme payı $k=25$ kullanılabilir. $2y\ge3x$ ise $g\ge b=\lceil3x/5\rceil$ sağlayan en az dört öteleme vardır. Aksi takdirde $xy\le n+3x+(x+y-7)(b-1)$ elde edilir. Bölüm 19'dan bir kaydırmada $s=\lambda_X(d)\le x/2$. Bölüm 16 ve 23 ile
$$25(b-1-s)(x-s)<x^2$$
olur. Oysa $25(b-1-s)\ge2x$, $x-s\ge x/2$. Dolayısıyla $2y<3x$ olmalıdır.

$g(z)=c$, $Z=X\cap(Y-z)$ olsun. Ortalama sınırından $10c\ge3x+2y$. Her $b\in B$ için $|Z\cap(Z+b-z)|\le1$ çünkü bu kesişim $b$ satırındaki isabetlerle sınırlıdır. Bu yüzden $d\ne0$ ve $C=Z\cap(Z-d)$ öyle seçilebilir ki $m'=|C|$ için
$$c^2\le c+n+(p-n-1)m'.$$
Bu iki eşitsizlik $m'\ge2$ ve $28(m'-1)>x+y+n-8$ gerektirir. Sayısal adımda $a=y-x\ge0$ ile $10c\ge5x+2a$ yazılır. Tersine $28m'\le3x+a+20$ varsayılırsa $28(c^2-c-n)\le(2x+a-5)(3x+a+20)$ çıkar. Oysa $c\ge(5x+2a)/10$ ve $n\le x$ olduğundan sol taraftan sağ tarafı çıkarıp 25 ile çarparsak en az
$$25x(x-67)+5(3x-103)a+3a^2+2500$$
elde ederiz. Bu sayı $x\ge70$ ve $a\ge0$ için pozitiftir.

Öte yandan $C$ hem $X$ hem $Y$ içinde iki ayrı konuma sığar. Bölüm 15'teki ters sıralı katman hesabı
$$x+y+28(m'-1)\le |X-C|+|Y-C|$$
verir. Hiçbir $b\in B$ için $z-b\in X-C$ ve $b\in Y-C$ aynı anda olamaz. Olsaydı tek isabet hem $a\in C$ hem $a+b\in C+z$ sağlardı. Bu kez $a+d$ de ikinci bir isabet verirdi. Böylece $|X-C|+|Y-C|\le 2p-n$. Bu bir çelişkidir. **Ouyang.high_count**, **Ouyang.high_constraint**, **Ouyang.repeat_peak**, **Ouyang.overlap_saving**, **Ouyang.strong_cost**, **Ouyang.aligned_contradiction** ve **Ouyang.short_direction** bu adımları doğrular.

## 29. 96 sınırı

$x\ge97$ varsayalım ve $r=\min_{d\ne0}\lambda_B(d)$ olsun. Bölüm 28 ve tek parça durumuyla $2\le r\le29$. Bölüm 9 sayesinde $r<n$. En az dört ötelemede $g\ge b=\lceil x/2\rceil$ olmalıdır. Aksi durumda $2xy\le2n+6x+(x+y-7)(x-1)$ elde edilir. $r$ kayıplı bir yönde $\lambda_X(d)\le r+6\le s$ seçelim. Bölüm 16'nın kuvvetlendirilmiş hali
$$2k(b-1-s)(x-s)+6x+(x-n)x<2nx$$
verir. Aşağıdaki satırların her biri bu eşitsizlikle çelişir.

| Koşul | $k$ | $s$ |
|---|---:|---:|
| $r\le3$, $n\le64$ | 2 | 9 |
| $r=4$ | 3 | 10 |
| $5\le r\le12$ | 4 | 18 |
| $13\le r\le20$ | 8 | 26 |
| $21\le r\le29$ | 16 | 35 |

Örneğin $r=4$ için $3(x-22)(x-10)+6x<2x^2$ gerekir. $x=97+v$, $v\ge0$ yazılarak her satırın çelişkisi doğrulanır.

Son olarak $r\le3$, $n\ge65$ ise ilk adımda $B$ dışında $g\le10$ olan en az iki nokta vardır. Bölüm 11'den $B+\{0,d,-d\}$ en az $n+4$ noktadır. İkinci bir adımla $g\le19$ sağlayan en az $n+5$ nokta elde edilir. Bölüm 16'daki $F(b)\le j<F(10)$ aralığındaki eşikler için kazanç iki, daha dar $F(b)\le j<F(19)$ aralığı için en az üçtür. Gerçekten, ikinci durumda $U$ en çok iki elemanlı ise $|V|\ge5$ yeterlidir. Diğer durumda Bölüm 27 kullanılır. Sonuç
$$2(b-10)(x-9)+(b-19)(x-18)+x+4c+(x-n)c\le nx$$
olur. $x=97$ için doğrudan, $x\ge98$ için $x^2-108x+1044>0$ ile çelişiriz.

**Ouyang.twin_bonus**, **Ouyang.tiny_loss_bound**, **Ouyang.ninety_six_obstruction** ve **Ouyang.ninety_seven_rows** böylece her engel için $9\le n\le x\le96$ gösterir. Bu sınıra ulaşmak için Rust aramasının sonucu kullanılmamıştır.

## 30. En az satırlı engelin zorunlu özellikleri

Sabit bir asal için engel bulunuyorsa $n$'yi en küçük yapan birini seçebiliriz. Böyle bir engelin iki yönünde de şu ilke geçerlidir. $X$'i $U$'ya genişletip $B$ yerine daha küçük, boş olmayan $V$ alırsak ve $Y$ aynı kalırsa, her satırda en çok bir isabet koşulu $|U|+|V|<x+n$ gerektirir. Aksi durumda $U$'dan $x+n-|V|$ eleman seçince, gerekiyorsa işaretleri değiştirerek ilk sıraya geri dönüp daha küçük bir engel elde ederdik.

$B_1=\{b\in B:g(b)=1\}$ olsun. Her $a\notin X$ için $a+b\in Y$ yapan en az iki $b\in B_1$ vardır. Tek bir satır yeterli olsaydı o satırı silip $a$'yı ekleyebilirdik. Ayrıca $X_0=X\setminus(Y-B)$ hiç isabet almayan sütunlar olsun. Sıfırdan farklı $u$ için $0<\lambda_B(u)<n$ olduğunda

$$|(X_0+u)\setminus X|<\lambda_B(u).$$

Gerçekten $b,b+u\in B$ koşulunu sağlayan satırları tutarsak $X_0+u$ hiçbir isabet eklemez. Sonuçlar **Ouyang.minimum_of_obstruction**, **Ouyang.Minimum.tight**, **Ouyang.Minimum.dual**, **Ouyang.Tight.twice** ve **Ouyang.Tight.extend** ile denetlendi.

## 31. Tümleyen üzerinden ikinci moment

$D=Y^c$ ve $w(v)=|(D+v)\cap X|$ yazalım. $v\in-B$ olduğunda $w(v)\ge x-1$. Daha genel olarak alt sınır $x-h$ ve $\ell=d+h-x\ge0$ olsun. Bu kez ağırlıklar

$$F(w)=w(w+\ell),\qquad W(u)=(r_X(u)-h)_+ r_D(u)$$

olur. $v\in-B$ ise $W(u)\le F(w(v+u))$. Çünkü $w$'deki azalma $\lambda_X(u)$ ve $\lambda_D(u)$ ile ayrı ayrı sınırlıdır.

$U_j=\{u\ne0:W(u)>j\}$ olsun. Her $u\in U_j$ için $r_X(u)\ge h+1$. Köşegenin $x$ çiftini ayırarak $|U_j|(h+1)\le x(x-1)$ buluruz. Bu yüzden

$$x(x-1)<(p+1-n-k-q)(h+1)$$

koşulunda $|U_j|\le p-n-k-q$. $U_j$ boş değilse simetri nedeniyle en az iki elemanı vardır. $|B+V|\ge\min(p-q,n+|V|+k-1)$ eşitsizliğini $|V|\ge3$ için kabul edelim. Aynı eşitsizlik $-B$ için de geçerlidir. Böylece $-B+(U_j\cup\{0\})$ en az $n+|U_j|+k$ nokta içerir. $-B$ dışında $w\ge a$ olan en az $k$ nokta varsa, $U_j$ boşken de $j<F(a)$ eşiklerinde en az $k$ katkı vardır.

Eşikleri toplamak ve $\sum w^2=\sum r_X r_D$ kullanmak

$$dh+kF(a)+n(x-h)d\le dx+d^2h+\ell dx$$

verir. Burada $x\ge h$. Bir yön için $s\ge\lambda_X(u)$, $s+1\le x$ ve $k\le\lambda_B(u)$ ise $-B+u$ kümesinden en az $k$ dış nokta $w\ge x-1-s$ sağlar. $h=1$ alıp sadeleştirelim.

$$ k(x-1-s)(d-s)\le d(2n-x-5). \tag{1}$$

Bu hesap **Ouyang.dense_bound** ve **Ouyang.dense_direction** içindedir.

## 32. İki isabet ve ikinci dereceden sınır

Genel sayımda küçük taraf $x$, büyük taraf $y$, satır başına isabet sınırı $h$ ve $z=x+y+n-p$ olsun. Bölüm 13’teki ağırlıklı hesapta büyüklük farkını atmayalım. En yüksek isabet sayısı $c>h$ ise

$$hx+zc(x+h)+h(y-x)(x-c)\le (2h+1)xc+nh(c+x).$$

$h=2$ ve $y+1\ge x+n$ halinde, $(n-1)(x-c)\le(y-x)(x-c)$ sayesinde $z(x+2)+2\le5x+4n$ elde edilir. Bir yönde $r=\lambda_B(u)<n$, $s=\lambda_X(u)$ olsun. $X\cup(X+u)$ ve $B\cap(B-u)$ kullanılırsa yeni boyutlar $x+s$ ve $n-r$ olur. $p\ge4x+1$ ve $s\le r+6$ yeterli alan sağlar. $s<r$ ise doğrudan, diğer durumda iki isabet hesabıyla

$$(4+s-r)(x+s+2)+2+4r\le5(x+s)+4n. \tag{2}$$

Şimdi $p\ge81$ ve $x(x-1)<2(p-n-4)$ varsayalım. Bütün sıfır dışı yönlerde $\lambda_B\ge4$ ise $(q,k)=(1,3)$ kullanılabilir. Bölüm 19'dan $2s\le x$ olan bir yön alalım. (1) eşitsizliği $2d(x+4)+8d(x-n)\le3x(x-2)$ gerektirir. Sol taraf en az $2(2x-4)(x+4)$ olduğundan çelişki çıkar.

Bir yönde $r\le3$ ise $s\le9$ ve $(q,k)=(3,2)$ alınabilir. (1) önce $x\le20$ verir. Artık $p\ge4x+1$ ve (2) uygulanır. İki eşitsizlik sırasıyla $s\le7$, $x\le14$, $s\le5$, $x=9$ verir. Son durumda Bölüm 19'dan $s\le4$ olan bir yön seçince (1) ile yine çelişiriz. Sonuç olarak her engel için

$$p\ge81\quad\Longrightarrow\quad 2(p-n-4)\le x(x-1).$$

Bu adımlar **Ouyang.accurate_two**, **Ouyang.wide_shift**, **Ouyang.quadratic_side** ve **Ouyang.quadratic_obstruction** ile doğrulandı.

## 33. Asal sayı için 251 sınırı

$p\ge257$ varsayarsak Bölüm 32 ve $n\le x$ nedeniyle $22\le x\le96$. Satır sayısı için $n\le m'\le x$ şeklinde bir üst sınır seçelim ve $y_0=\max(x,261-x-m')$ yazalım. Bu durumda $y\ge y_0$. En az dört noktada $g\ge b$ almak için

$$ b=1+\left\lfloor\frac{xy_0-m'-3x-1}{x+y_0-7}\right\rfloor $$

yeterlidir. Aksi halde $B$ üzerindeki isabetler en çok $n$, üç noktanın katkısı en çok $3x$, geri kalanların her birinin katkısı en çok $b-1$ olur.

Bölüm 16'daki kazancı tam değeriyle kullanalım. $F(g)=(c-g)_+(x+1-g)_+$ için

$$F(1+s)-F(b)=(b-1-s)(x-s+c-b)$$

eşitliği $1+s\le b\le c$ iken geçerlidir. Aksi durumda solda farkın pozitif kısmı ve sağda $(b-1-s)_+$ kullanılır. $b\le c\le x$ aralığında bu maliyet doğrusaldır. $Q_s(c)=(b-1-s)_+(x-s+c-b)$ yazalım. Tabloda $t=x$ iken $Q_t=0$. Bir engel

$$ kQ_s(c)+Q_t(c)+x+4c+(x-m')c+(y_0-x)(x-c)\le m'x $$

gerektirir. $r=\min_{u\ne0}\lambda_B(u)$ değerine göre aşağıdaki üst sınırları kullanabiliriz.

| Koşul | $m'$ | $s$ | $k$ | $t$ |
|---|---:|---:|---:|---:|
| $r\le3$, $n\le64$ | $\min(x,64)$ | $x\le64$ ise 7, diğer durumda 9 | 2 | $x$ |
| $r\le3$, $n\ge65$ | $x$ | 9 | 2 | 12 |
| $r=4$ | $x$ | 10 | 3 | $x$ |
| $5\le r\le9$ | $x$ | $\min(\lfloor x/2\rfloor,15)$ | 4 | $x$ |
| $10\le r\le12$ | $x$ | $\min(\lfloor x/2\rfloor,18)$ | 5 | $x$ |
| $13\le r\le18$ | $x$ | $\min(\lfloor x/2\rfloor,24)$ | 8 | $x$ |
| $19\le r\le23$ | $x$ | $\min(\lfloor x/2\rfloor,29)$ | 14 | $x$ |
| $24\le r$ | $x$ | $\min(\lfloor x/2\rfloor,35)$ | 19 | $x$ |

İlk satırda $x\le64$ ise (2) doğrudan $s\le7$ verir. İkinci satırda iki adım atınca $B$ kaybı en fazla 6'dır, bu yüzden $X$ kaybı en fazla 12'dir. Son satırda $x\ge70$ ise Bölüm 28'deki $r\le29$ kullanılır. Daha küçük $x$ için $\lfloor x/2\rfloor$ yeterlidir.

**Ouyang.all_trials** her $22\le x\le96$ ve her uygulanabilir satır için $c=b$ ve $c=x$ uçlarında bu eşitsizliğin sağlanamadığını Lean çekirdeğinde doğrular. **Ouyang.charge_endpoints** doğrusallıkla ara değerleri de eler. **Ouyang.byte_prime** her engel için $p\le251$ sonucunu verir. **Ouyang.byte_bound** 251'den büyük her asal için varsayımı kanıtlar. Bu adım dışarıdaki bir arama sonucuna dayanmaz.

## 34. Sonlu kısımda hangi sayıları tutuyoruz?

Bundan sonra $29\le p\le251$ asal olsun. Bölüm 29'dan $n\ge9$, kapasite koşulundan $3n\le p$ gelir. $27$ ve $28$ asal değildir. Bölüm 2'deki $x,y$ için $y\ge n+4$ de geçerlidir. Çünkü $T$ en az $n+4$ elemanlıdır ve $y=\max(|A|,|T|)$ olur. Böylece

$$
n\le x\le \min\left(96,(n-2)^2,3n-8,p-2n,
  \left\lfloor\frac{p+4-n}{2}\right\rfloor\right),\qquad y=p+4-x-n.
$$

$p\ge81$ ise Bölüm 32'deki ek koşulu, $2(p-n-4)\le x(x-1)$ eşitsizliğini de uygularız. Bunlar 45 asal için 41 415 adet $(p,n,x)$ üçlüsü bırakır. Burada bir sayı üçlüsü çok sayıda farklı kümeyi temsil edebilir.

Sıfırdan farklı yönlerdeki en küçük kayıpları

$$
r=\min_{d\ne0}\lambda_B(d),\qquad
s=\min_{d\ne0}\min\{\lambda_X(d),\lambda_Y(d)\}
$$

olarak yazalım. Tek parça durumunun elenmesi $r\ge2$ verir. $B$'nin iki farklı elemanının farkı yönünde bir ortak nokta bulunduğundan $r<n$. Cauchy–Davenport ile $s\ge1$. Bölüm 19 ve bir $r$ yönünde Bölüm 13'teki birleşim hesabı, $2s\le x$ ve $s\le r+6$ verir. Kullanılan aralıklar

$$
[2,3],\{4\},\{5\},\{6\},[7,8],[9,10],[11,14],[15,18],[19,23],[24,29],[30,99]
$$

olup son nokta $r<n\le96$ için yeterlidir. Her $[\ell,h]$ aralığında $r\ge\ell$ bilgisiyle bir $k$ seçilir. $k=2$ için $q=3$, daha büyük $k$ için $q=1$ alırız. Amaç, her $|Q|\ge3$ için

$$
|B+Q|\ge \min(p-q,n+|Q|+k-1) \tag{3}
$$

sağlamaktır. $k=2$ Bölüm 11'den gelir. $k=3,4$ için $\ell\ge k+1$ yeterlidir. Burada $p\ge3n$ ve $n\ge9$ sayesinde küçük büyüme sonuçlarının istediği $p\ge n+16$ koşulu sağlanır. $\ell\ge2k$ ise Bölüm 14 uygulanır.

Kalan denemelerde $t=k-2$ ve $\ell\ge t+3$ olsun. (3) bozulursa, $|B+V|\le n+|V|+t$ ve $|B+V|\le p-2$ sağlayan, en az iki elemanlı en küçük $V$ seçilebilir. $m'=|V|$ diyelim. Bölüm 14'ten $m'\le t+3$. $V$'nin iki elemanıyla $B$'yi ayrı ayrı ötelemek de $n+\ell\le n+m'+t$ verir. Böylece $m'\ge3$. $m'=3$ ise Bölüm 26'dan $2(p-n)\le(3+t)(4+t)$. $m'\ge4$ ise aynı bölümdeki güçlendirilmiş eşitsizliğe $m'-2$ konularak

$$
2(m'-2)(p-n)\le(2m'+t-2)^2
$$

elde edilir. Olası her $m'$ için ilgili eşitsizlik çelişki verirse bu $k$ kullanılabilir. Uygulama $k=2$ ile başlar ve geçerli artışları dener. En güçlü artışı bulduğumuzu varsaymamız gerekmez.

Lean'de **Ouyang.bands_cover**, **Ouyang.chosen_growth**, **Ouyang.profile_of_gain** ve **Ouyang.clear_prime** bu aktarımı kanıtlar.

## 35. İki tepe ve öteleme kayıpları

$g(u)=|(X+u)\cap Y|$ olsun. $c$ en büyük, $b$ ise büyükten küçüğe sıralamada $(q+1)$'inci değerdir. Eşit değerler ayrı ayrı sayılır. Özellikle en az $q+1$ noktada $g\ge b$, en fazla $q$ noktada $g>b$ olur. $b\le1$ olsaydı toplam $xy$ en fazla $p+3x$ olurdu. Bu $y\ge x\ge n\ge9$ ve $p=x+y+n-4$ ile çelişir. O halde $2\le b\le c\le x$.

İki ayrı ötelemede elde edilen, biri $c$ diğeri en az $b$ elemanlı iki kesişim $Y$ içindedir. Ortak kısımları, iki farklı $X$ ötelemesinin kesişiminde olduğundan en fazla $x-s$ noktadır. Dolayısıyla

$$s+b+c\le x+y.$$

$Z=X,Y$ için aşağıdaki sayıları kullanalım.

$$
G_i=|\{u:g(u)\le i\}|,\qquad
T_i^Z=|\{u\ne0:\lambda_Z(u)\le i\}|.
$$

$Q_i=\{u:\min(\lambda_X(u),\lambda_Y(u))\le i\}$ yazalım. $B+Q_i$ üzerindeki isabet sayısı en fazla $i+1$ olur. $i\ge s$ ise $Q_i$, sıfırı ve birbirinin negatifi iki sıfır dışı yönü içerir. Böylece (3) uygulanabilir. $n+k+2+q\le p$ olduğundan

$$G_1\ge n,\qquad G_{s+1}\ge n+k+2.$$

Ayrıca $i+1<c$ iken $G_{i+1}<p$ olur ve Cauchy–Davenport $G_{i+1}\ge n+T_i^Z$ verir. $s\le i$ ve $i+1<b$ ise en az $q+1$ nokta sayılanların dışındadır. Bu kez (3) ile

$$G_{i+1}\ge n+T_i^Z+k.$$

Tepelerin tanımıyla $G_b\ge p-q$, $G_{b-1}\le p-q-1$ ve $G_{c-1}\le p-1$ de geçerlidir. Bu kısıtlar gerçek bir engelin dağılımlarına uygulanır.

Toplam $xy$ için $B$'deki $n$ noktayı, $B$ dışındaki en az $k+2$ küçük isabeti ve kalan büyük isabetleri ayıralım. Kalanların en fazla $q$ tanesi $b$'den büyük olduğundan

$$ xy\le n+(k+2)(s+1)+qc+(p-n-k-2-q)b. \tag{4} $$

Bölüm 16'daki ağırlıklı sayımda, $B$ dışındaki düşük isabetler ile $g\ge b$ olan en az $q+1$ ötelemeyi kullanırsak

$$
P(s,b,c)=k(b-1-s)_+(x-s+c-b)+x+4c+(x-n)c+(y-x)(x-c)\le nx. \tag{5}
$$

(4) ve (5), $s$ için toplu eleme yapmayı sağlar. $s\le U$ iken (4)'te önce $c$ yerine $x$ koyarak $b$ için $b_0\ge2$ alt sınırını, sonra $b$ yerine $c$ koyarak $c$ için $c_0\ge b_0$ alt sınırını alırız. Buradaki alt sınırlar, paydası pozitif bir kesrin yukarı yuvarlanmasıyla elde edilir. Bölüm 33'ün ağırlık farkı $P(U,b_0,c)\le P(s,b,c)$ verir. Sabit $U,b_0$ için $P$ değişken $c$'de doğrusaldır. $c_0>x$ ise veya her iki uçta $P(U,b_0,c)>nx$ ise $s\le U$ aralığının bütünü elenir. (5)'te $c\ge b$, $(y-x)(x-c)\ge0$ kullanılarak ayrıca

$$b\le b_1=\min\left(x,\left\lfloor
\frac{(n-1)x+k(1+s)(x-s)}{k(x-s)+4+x-n}\right\rfloor\right)$$

elde edilir. Lean'de **Ouyang.Profile.transfer**, **Ouyang.Profile.mass**, **Ouyang.Profile.two_peaks**, **Ouyang.Profile.price_bound**, **Ouyang.Profile.possible_price** ve **Ouyang.Profile.high_b** bu hesapları içerir.

## 36. İki isabet sınırının yeniden kullanımı

$\ell\le r=\lambda_B(d)\le h<n$ olsun. $u=\lambda_X(d)>h$ durumunu inceleyelim. $X'=X\cup(X+d)$ kümesinin $x+u$ elemanı vardır. $B$ ile $B-d$ kesişiminden $m'=n-h$ nokta seçilebilir. Bu noktalarda $|(X'+z)\cap Y|\le2$ olur. $B\cup(B-d)$ üzerindeki en az $n+\ell$ noktada isabet en fazla $u+1$ olur.

$a=\min(x+u,y)$, $a'=\max(x+u,y)$, $v=h+\ell$ ve $w=\max_z|(X'+z)\cap Y|$ olsun. İlk küme genişletildiğinden $w\ge c$. Ortalama ve Bölüm 32'deki iki isabet sınırı şunları gerektirir.

$$
aa'\le 2m'+v(u+1)+(p-m'-v)w,
$$
$$
2a+(a+a'+m'-p)w(a+2)+2(a'-a)(a-w)
   \le 5aw+2m'(w+a).
$$

İlk eşitsizlik ve $w\ge c$ bir alt sınır verir. Üst sınır $w\le a$ olur. İkinci eşitsizlik $w$'de doğrusal olduğu için uçları denemek yeterlidir. $u\le h+6$ olduğundan yalnızca $h+1,\ldots,h+6$ değerlerini denemek gerekir. Hiçbiri olanaklı değilse $u\le h$ kalır. Aynı hesabı $(Y,-B,X)$ için de yaparız. İki üst sınırın küçüğü $s$ için geçerlidir.

Tarama $h\le10$ ve $h<n$ olduğunda önce $w\ge0$ ile bu sınırı kullanır. $h\le4$ olduğunda her aday $c$ için $w\ge c$ de uygulanır. Bunlar yalnızca gerekli koşullardır. Dayanaklar **Ouyang.shifted_two**, **Ouyang.TwoPossible.test** ve **Ouyang.Profile.shift_limit**.

## 37. Merkezlenmiş ikinci ve üçüncü momentler

Her $Z$ kümesi için $z=|Z|$, $U_Z=z(p-z)$ ve $f_Z(a)=p\,1_Z(a)-z$ olsun. İki küme için

$$ D_{ZW}(d)=p|(Z+d)\cap W|-|Z||W|,\qquad
V_{ZW}=\sum_d D_{ZW}(d)^2,\qquad C_{ZW}=\sum_d D_{ZW}(d)^3. $$

$D_{ZZ}(d)=U_Z-p\lambda_Z(d)$ ve $\sum_dD_{ZW}(d)=0$. Bölüm 9'daki enerji eşitliğini merkezleyince $V_{XY}=\sum_dD_{XX}(d)D_{YY}(d)$ olur. Bu yüzden her $i,j\in\mathbb Z$ için

$$2ij V_{XY}\le i^2V_{XX}+j^2V_{YY}. \tag{6}$$

Üçüncü momentte kullandığımız özdeşlik, [Lev ve Shkredov'un üçlü korelasyon sayımıyla](https://math.haifa.ac.il/seva/Papers/PopGap.pdf) ilişkilidir. Burada iki farklı merkezlenmiş fonksiyonu ele alıyoruz. $L_Z(u,v)=\sum_a f_Z(a)f_Z(a+u)f_Z(a+v)$ yazalım. $\sum_a f_X(a) f_Y(a+d)=pD_{XY}(d)$ eşitliğinin küpünü açıp, üç indisten ilkini sabit tutarak diğer ikisinin farklarını $u,v$ seçersek

$$p^3 C_{XY}=\sum_{u,v} L_X(u,v)L_Y(u,v).$$

Dolayısıyla $i^2C_{XX}+2ijC_{XY}+j^2C_{YY}\ge0$. Bu eşitsizliğin sağladığı bilgiyi artırmak için $iL_X+jL_Y$ fonksiyonunun kareleri toplamında $u=0$, $v=0$ ve $u=v$ doğrularını tutalım. Üç doğru eşit katkı yapar. Başlangıç noktası üç kez sayıldığından iki kez çıkarılmalıdır. $f_Z^2=(p-2z)f_Z+U_Z$ ve $\sum_a f_Z(a)=0$ kullanınca $L_Z(0,d)=p(p-2z)D_{ZZ}(d)$ bulunur.

$\alpha=i(p-2x)$, $\beta=j(p-2y)$ için sonuç

$$
\begin{aligned}
3(\alpha^2V_{XX}+2\alpha\beta V_{XY}+\beta^2V_{YY})
&\le p(i^2C_{XX}+2ijC_{XY}+j^2C_{YY})\\
&\quad+2(\alpha U_X+\beta U_Y)^2
\end{aligned} \tag{7}
$$

olur. (6) ve (7) yalnızca $g,\lambda_X,\lambda_Y$ değerlerinin ayrı ayrı dağılımlarını kullanır. Bunların tek tek hangi kaydırmada alındığı bilinmeden de geçerlidir. Lean'de **Ouyang.cubic_identity**, **Ouyang.weighted_variance** ve **Ouyang.axis_moment** bu sonuçları kanıtlar.

## 38. Bir kayıp düzeyini topluca elemek

$s$ bilindiğinde $b_1$ Bölüm 35'teki üst sınır olsun. $w=pb_1-xy$, $H=px-xy$, $L=p-xy$ yazalım. $L\le0\le w$ durumuyla ilgileniyoruz. $D=D_{XY}$ için $D\le H$ ve $B$ üzerinde $D\le L$ olur. $D>w$ sağlayan en fazla $q$ nokta vardır. Bu nedenle

$$C_{XY}+n(w-L)L^2\le wV_{XY}+q(H-w)H^2.$$

Nitekim $D^3+(w-D)D^2=wD^2$ eşitliğini toplarken $B$ üzerindeki ikinci terim en az $(w-L)L^2$, olumsuz her katkı ise en az $-(H-w)H^2$ olur.

$Z=X,Y$ için $M_Z=U_Z-ps$ ve $d_Z=-\lceil(M_Z+w)/2\rceil$ yazalım. $D_{ZZ}(u)\le M_Z$ sınırı $u\ne0$ için geçerlidir. Sıfırda değer $U_Z$ olur. $D_{ZZ}$'nin toplamı sıfır olduğu için $(M_Z-D_{ZZ})(D_{ZZ}-d_Z)^2$ ifadesini toplayarak

$$C_{ZZ}\le -wV_{ZZ}+pF_Z,\qquad F_Z=M_Zd_Z^2+s(U_Z-d_Z)^2$$

bulunur. Burada $M_Z+2d_Z\le-w$ kullandık. $C_{XX}+2C_{XY}+C_{YY}\ge0$ ve $2V_{XY}\le V_{XX}+V_{YY}$ ile

$$2n(w-L)L^2\le p(F_X+F_Y)+2q(H-w)H^2$$

zorunludur. Tarama bu sınırı $k\ge3$ olduğunda kullanır. Dayanaklar **Ouyang.cube_cap**, **Ouyang.cubic_bound** ve **Ouyang.Profile.possible_cube**.

## 39. Kayıp katmanlarını doğrusal eşitsizliklerle karşılaştırmak

$Z=X$ veya $Y$, $a=|Z|$ ve $T_i=T_i^Z$ olsun. $0\le j\le i\le a$ için $\lambda_Z(u+v)\le\lambda_Z(u)+\lambda_Z(v)$ ve Cauchy–Davenport

$$T_{i+j}\ge\min(p-1,T_i+T_j)$$

verir. Ayrıca sıfır dışındaki kaydırmalarda toplam özkesişim $a(a-1)$ olduğundan

$$(a-i)(T_i-T_j)+(a-j)T_j\le a(a-1).$$

$0\le d,e\le w$ ve

$$d\,a(a-1)\le w(p-1)(a-i),\qquad(d+e)a(a-1)\le w(p-1)(a-j)$$

koşullarını sağlayan tamsayılar seçelim. O zaman

$$dT_i+eT_j\le wT_{i+j}. \tag{8}$$

İlk alt sınırda minimum $T_i+T_j$ ise sonuç doğrudandır. Minimum $p-1$ ise sol tarafı $d(T_i-T_j)+(d+e)T_j$ olarak yazıp özkesişim sınırını kullanırız. Bu adım **Ouyang.linear_growth** teoremidir.

## 40. Sayısal bir belgenin kanıtladığı şey

Sabit $p,n,x,y,q,k$ ve bir pencere, yani $s_0\le s\le s_1$, $b_0\le b\le b_1$, $c_0\le c\le c_1$ aralıkları verilsin. Bu bölümde alt ve üst indisler pencere uçlarını gösterir. Bölüm 35'teki alt ve üst sayımlar, (6), (7), (8) ve

$$\sum_u g(u)=xy,\qquad \sum_{u\ne0}\lambda_Z(u)=U_Z$$

kullanılır. Tüm eşitsizlikler küçük taraf solda olacak şekilde düzenlenir. Eşitsizliklerin katsayıları negatif olmayan tamsayılardır. Eşitliklerin katsayıları her iki işareti alabilir. Örneğin $i+1<c_0$ için $T_i^Z-G_{i+1}\le -n$ geçerlidir. $s_1\le i$ ve $i+1<b_0$ ise sağ taraf $-n-k$ olur. Kesişim ve kayıp değerlerinin hangi noktada alındığına bakmadan doğrusal birleşim şu biçime gelir.

$$\sum_u P(g(u))+\sum_{u\ne0}\left(Q(\lambda_X(u))+R(\lambda_Y(u))\right)\le K.$$

$P,Q,R$ birer tamsayı fonksiyonudur. Her biri derecesi en fazla üç olan bir polinom ile eşik gösterge fonksiyonlarının toplamıdır. $K$, sağ tarafların aynı katsayılarla toplanmasıyla bulunur. Bölüm 9'daki enerji özdeşliğini bir kez daha kullanabiliriz.

$$\sum_u g(u)^2-\sum_{u\ne0}(x-\lambda_X(u))(y-\lambda_Y(u))=xy.$$

Bu eşitliği $\eta\ge0$ ile çarpıp önceki eşitsizliğe ekleyelim. $a_Z=\min(|Z|,p-|Z|)$ olsun. Aşağıdaki iki alt sınırı pencerenin tamamında denetlemek için sonlu sayıda tamsayı işlemi yeterlidir.

$$
\begin{aligned}
P(t)+\eta t^2&\ge L_G &&(0\le t\le c_1),\\
Q(i)+R(j)-\eta(x-i)(y-j)&\ge L_X+L_Y
   &&(s_0\le i\le a_X,\ s_0\le j\le a_Y).
\end{aligned}
$$

Böylece

$$pL_G+(p-1)(L_X+L_Y)>K+\eta xy \tag{9}$$

ise pencere imkânsızdır. $\eta=0$ durumunda iki kayıp için ayrı ayrı minimum almak yeterlidir. Tam olarak 36 belgede $\eta>0$ olduğundan kayıp çiftleri birlikte kontrol edilir.

Katsayıları ararken her değerin kaç kez alındığını gösteren değişkenlerin gerçel sayı olmasına izin veriyoruz. Bu aramanın ürettiği katsayılar ölçeklenip yuvarlandıktan sonra (9) baştan sınanır. Çözücünün durum kodu, sayısal toleransı ve kayan noktalı hesabı Lean'deki ispatın öncülleri arasında bulunmaz.

**Ouyang.Rule.valid** her satırın doğruluğunu, **Ouyang.combine_valid** birleşimi, **Ouyang.Certificate.excludes** ise (9)'un çelişki verdiğini kanıtlar. Çok sayıda tamsayı karşılaştırmasını hızlandırmak için 128 konuma kadar değerler $2^{224}$ tabanında tutulur. **Ouyang.Packed.check_valid**, boyut ve taşıma sınırlarını kontrol ederek bu hesabın tek tek karşılaştırmalara karşılık geldiğini gösterir. İkinci denetleyici olan **verification/check_tables.py** aynı değerleri basamaklara paketlemeden hesaplar.

## 41. Altı eşitsizlikle bir örnek

$p=31$, $n=x=10$, $y=15$, $q=1$, $k=3$ alalım. $s=5$, $7\le b\le9$, $7\le c\le10$ penceresini inceleyelim. Aşağıdaki katsayılar okunabilirlik için ana tablodakilerden ayrıca seçilmiş ve **verification/Worked.lean** içinde kontrol edilmiştir.

| Eşitsizlik | Çarpan |
|---|---:|
| $-G_1\le-10$ | $42\cdot10^8$ |
| $-G_9\le-30$ | $7\cdot10^8$ |
| $T_5^X-G_6\le-13$ | $3\cdot10^8$ |
| $T_5^Y-G_6\le-13$ | $3\cdot10^8$ |
| (6) için $(i,j)=(4,3)$ | $4900$ |
| (7) için $(i,j)=(4,3)$ | $1$ |

Son iki satırda $u=0$ özkesişimleri sağ tarafa geçirilir. Üç birinci moment eşitliği için sırayla $-28\cdot10^7,4\cdot10^7,0$ katsayılarını kullanırız. Enerji ek katsayısı $\eta=0$. Sonuçtaki $P,Q,R$ fonksiyonları sırasıyla $0,\ldots,10$, $5,\ldots,10$ ve $5,\ldots,15$ değerlerinde kontrol edilir. En küçük değerler

$$L_G=-2\,861\,276\,032,\qquad L_X=170\,080\,000,\qquad L_Y=-189\,768\,300.$$

Oysa $K=-90\,011\,332\,800$. Bu nedenle

$$31L_G+30(L_X+L_Y)-K=721\,126\,808>0.$$

Bu tek belge bütün pencereyi dışlar. Diğer pencerelerde de aynı doğrulama yapılır.

## 42. Aralıkların eksiksizliği ve sonuç

Bölüm 34'teki bir boyut üçlüsü için $r$'yi içerebilen her aralığı deniyoruz. Önce $U=\min(\lfloor x/2\rfloor,h+6)$ ile Bölüm 35'teki uç nokta testi uygulanır. Uygun durumlarda Bölüm 36 $U$'yu düşürür. Sonra $s=U,U-1,\ldots,1$ sırasıyla incelenir. Bir $s$ için uç nokta testi başarısız olursa daha küçük $s$'ler de elenir. Kübik eşitsizliğin başarısızlığı ise yalnızca o $s$ değerini eler.

Kalan her $s$ için $c$ ve $b$, (4), (5), $b\le c\le x$, $b\le b_1$ ve $s+b+c\le x+y$ koşullarına göre kapalı aralıklarda taranır. Her adımın gerçek bir engeli koruduğu ayrı bir sonuçtur. Son adımda, kalan her üçlünün boyutları ve $q,k$ değerleri aynı olan bir belgede yer aldığı kontrol edilir.

| Denetim düzeyi | Sayı |
|---|---:|
| Asal sayı | 45 |
| Olası $(p,n,x)$ | 41 415 |
| Boyut ve $r$ aralığı birlikte | 413 315 |
| İlk uç nokta testini geçen grup | 14 564 |
| Bir veya daha fazla son aday içeren grup | 1 494 |
| Grup içinde sayılan $(s,b,c)$ adayları | 35 412 |
| Tamsayı belgesi | 4 355 |
| Eşitsizlik çarpanı | 197 122 |

Aynı sayı üçlüsü farklı gruplarda ayrı ayrı sayılır. Bu sayımda tek bir üçlü birçok küme çiftini temsil edebilir. **Ouyang.Profile.clear_group**, **Ouyang.clear_size** ve **Ouyang.clear_prime** aralıklar ile gerçek kümeler arasındaki bağlantıyı kurar. **Ouyang.candidate_complete** olası asalların listesini, **Ouyang.finite_part** bu listenin her elemanının elendiğini doğrular. **Ouyang.no_obstruction** ile bütün asallara geçilir. Bölüm 2’deki eşdeğerlik sonucu **Ouyang.ouyang_1_13** ve doğrudan $f:B\to A$ kullanan **Ouyang.ouyang_function** teoremlerine dönüştürür.

## 43. Eşitlik ve boş küme

$2\le n\le m$, $m+2n\le p$ olsun. $A=\{0,\ldots,m-1\}$, $B=\{0,\ldots,n-1\}$ alınsın. $f(0)=0$ ve $b>0$ için $f(b)=m-1$ seçelim. İlk satır $1,\ldots,m-1$ toplamlarını verir. Öteki satırlar $b,\ldots,b+m-2$ aralıklarını verir. Birleşim tam $1,\ldots,m+n-3$ aralığıdır. Modülün etrafında dönme olmadığından tam $m+n-3$ farklı değer kalır. Bu örnek, her uygun boyut çifti için eşitliğin sağlanabildiğini gösterir. **Ouyang.sharp_for_sizes** bunu ana teoremi kullanmadan kanıtlar. $n=1$ durumunda ise tek satırda doğrudan $m-1$ farklı değer kalır.

$B=\varnothing$ kabul edilirse $S$ de boştur. Eşitsizlik tam $m\le3$ iken geçerlidir. $p=5$, $A=\{0,1,2,3\}$, $B=\varnothing$ örneği, boş kümeleri dışlamayan ifadeyi doğrudan çürütür. **Ouyang.literal_fails** bu örneği, **Ouyang.bound_iff** tüm istisnaları gösterir. **Ouyang.ouyang_explicit_iff** aynı sınıflandırmayı doğrudan $f:B\to A$ ile ifade eder.

Boyutlar sabitken tüm $A,B,f$ seçimleri üzerinden alınan minimumu **Ouyang.exact_minimum** tek bir teoremde verir.

$$
\min |S|=\begin{cases}
0 & n=0,\\
m-1 & n=1,\\
m+n-3 & n\ge2.
\end{cases}
$$

## 44. Boyut koşulundaki en küçük katsayı

Şimdi $m+2n\le p$ koşulunun yerine $m+cn\le p$ koyarsak ne olduğunu soralım. Burada $c$ sabit bir gerçel sayı ve $1\le n\le m$. Tüm asallarda, bütün $A,B,f$ seçimleri için $|S|\ge m+n-3$ sonucunu garanti eden katsayılar tam olarak $c\ge2$ olanlardır. Yeterlilik hemen gelir. $c\ge2$ için $m+2n\le m+cn\le p$ olur ve ana teorem uygulanır.

### Lev’in örneği

Gereklilik için [Ouyang’ın 1.11(i) numaralı teoremde Lev’e atfettiği](https://arxiv.org/pdf/2503.09121v3#page=4) [örnek ailesinin](https://arxiv.org/pdf/2503.09121v3#page=10) $\ell=1$ durumunu kullanıyoruz. $k\ge5$ tamsayı ve $p\ge3k$ asal olsun. Kümeleri kalıntı sınıfları olarak tanımlayalım.

$$A=\{0,k\}\cup\{2k,2k+1,\ldots,p-1\},\qquad B=\{-j:0\le j\le k+1\}.$$

$-j$ satırında $j=0$ ise 0 sütununu, $1\le j\le k$ ise $k$ sütununu, $j=k+1$ ise $2k$ sütununu yasaklayalım. Böylece

$$S=\{k,k+1,\ldots,p-1\}.$$

Bunu görmek için $0\le t<k$ alalım. $a-j=t$ olacaksa $a$’nın temsilcisi $t+j$ olmalıdır. Çünkü $0\le t+j\le2k<p$. Bu aralıktaki tek olası sütunlar $0,k,2k$’dır. Her satır için bunlardan tam biri $j,\ldots,j+k-1$ aralığında yer alır ve o sütun yasaktır.

Tersine $k\le t<p$ ise $a=\max(t,2k)$ ve $j=a-t$ seçelim. $0\le j\le k$ ve $a\ge2k$ olduğundan bu hücre serbesttir. Dolayısıyla $t$ gerçekten elde edilir. Bu iki yönü **Ouyang.lev_sums** kanıtlar.

### Katsayıyı küçültünce ne olur?

Burada $m=p-2k+2$, $n=k+2$ ve $|S|=p-k$. Özellikle $1\le n\le m$ ve
$$m+n=p-k+4<p,\qquad m+2n=p+6,\qquad |S|=m+n-4.$$

$c<2$ sabitken $(2-c)(k+2)>6$ olacak kadar büyük bir $k$ seçelim. Bu durumda her $p\ge3k$ asalı için aynı yapıyla

$$m+cn=p+6-(2-c)(k+2)<p$$

olur. Yani daha sıkı olan $m+cn<p$ bile yetmez. **Ouyang.lev_family**, **Ouyang.coefficient_failure** ve **Ouyang.coefficient_iff** aileyi, yeterince büyük her asalda ihlali ve katsayının tam eşiğini doğrular.

### Elle kontrol edilebilen örnek

$p=17$, $k=5$ alırsak $A=\{0,5,10,11,12,13,14,15,16\}$ ve $B=\{0,11,12,13,14,15,16\}$. $f(0)=0$, $f(11)=10$ ve kalan beş satırda $f(b)=5$ seçilir. $S$ tam $5,\ldots,16$ aralığıdır. $m+n=16<17$ iken $|S|=12<13$. **Ouyang.lev_seventeen** bu hesabı doğrudan denetler. $m+2n=23>17$ olduğundan örnek, 1.13’ün koşullarının dışında kalır. Bu katsayı hesabı $m+2n\le p+d$ biçiminde izin verilebilecek en büyük $d$ değerini belirlemez.

## 45. Karşılaştırma ve denetim

### Makaledeki soruyla eşleştirme

[Minghui Ouyang, Varsayım 1.13](https://arxiv.org/pdf/2503.09121v3#page=4) için fonksiyonun tanım kümesi $B$, değer kümesi $A$’dır. Yasaklanan çiftler $(f(b),b)$ biçimindedir. [MathDB’deki 367492 numaralı kayıt](https://mathdb.com/p/367492/the-small-set-function-restricted-sumset-conjecture) da toplam kümesini bu gösterimle verir. Eşleşme durumundan farklı olarak $f$ birebir olmak zorunda değildir. Aynı sütunun birden çok satırda silindiği Bölüm 43 örneği bu serbestliği kullanır.

[Duan, Ouyang ve Wang’ın çalışmasının ilk sayfası](https://ouyangminghui.me/papers/restricted-sumsets-ii.pdf#page=1), Huicochea’nın daha güçlü boyut koşullarıyla elde ettiği sonucu aktarır. Orada fonksiyon $A$ üzerinde tanımlıdır. Harfleri burada kullandığımız sıraya çevirince çok büyük asal koşuluna ek olarak $m+2n\le p-1800p^{31/32}$ gerekir. Bu notta $m+2n=p$ sınırı da kapsanır. Taradığımız kaynaklar bilimsel önceliği belirlemek için yeterli olmayabilir.

### İfadeden kanıta

**Ouyang/Exact.lean** içindeki **Ouyang.ouyang_explicit** teoreminin ifadesinde sadece Lean ve Mathlib tanımları vardır. Buradaki $a$ ve $b$ değişkenleri doğrudan $A$ ile $B$ elemanlarıdır. **Ouyang.sumset_formula** bu kümeyi satırların birleşimiyle özdeşleştirir. **Ouyang.ouyang_explicit_iff** boş satır kümesi dâhil tüm durumları sınıflandırır.

| İncelenecek adım | Dosya |
|---|---|
| Problem, satır ve silme kuralı | **Ouyang/Definitions.lean** |
| Eksik toplamlar üzerinden indirgeme | **Ouyang/Reduction.lean** |
| Sayısal sınırların birleştirilmesi | **Ouyang/Byte.lean** |
| Tamsayı eşitsizliklerinin doğrulanması | **Ouyang/Certificate.lean** |
| Asalların kapsanması ve son çıkarım | **Ouyang/Conclusion.lean** ve **Ouyang/Main.lean** |
| Eşitlik örneği ve gerçek minimum | **Ouyang/Sharpness.lean** ve **Ouyang/Exact.lean** |
| Koşuldaki en küçük katsayı | **Ouyang/Coefficient.lean** |

### Yeniden hesaplama

Proje kökündeki **verify.sh** derlemeyi, on iki sonucun aksiyom denetimini ve tamsayı belgelerinin Python ile ikinci kez hesaplanmasını çalıştırır. **verification/Audit.lean** 201 sonucun aksiyomlarını listeler. **verification/Worked.lean** Bölüm 41’deki belgeyi, **verification/Arithmetic.lean** Bölüm 28’deki açılımı, **verification/Illustration.lean** sonuç raporundaki tabloyu denetler.

**verification/Replay.lean** bağımlılıkları yükleyip 197 yerel modüldeki 7 249 teoremi [Lean çekirdeğine](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) yeniden gönderir. Ön aramadaki Rust programı ve doğrusal program çözücüsü kanıtın bağımlılıkları arasında yer almaz. **Ouyang.ouyang_explicit** ve **Ouyang.exact_minimum** için bildirilen aksiyomlar **propext**, **Classical.choice** ve **Quot.sound** ile sınırlıdır.

**verification/external.sh** ana teoremlerle birlikte bunların gerektirdiği tüm bildirimleri dışa aktarır. İki çalıştırmadaki verinin SHA-256 özeti aynıdır. On iki ana sonucu ve bağımlılıklarını hem boş bir Lean çekirdeği hem de Rust’ta bağımsız geliştirilmiş Nanoda kabul etti. Nanoda 22 030 bildirimi denetledi. Üç standart aksiyomun dışına çıkıldığında kullanılan yapılandırma hata verir.

Çekirdek denetimi biçimsel önermeyi kapsar. Özgün makaleyle eşleşme, yazılı açıklamalar ve bilimsel öncelik ayrıca incelenmelidir.
