import SolitonClassification.Endpoint.Envelope

/-! # Two rational Bernstein expansions -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Endpoint

theorem weighted {c b x : ℝ} (e : |c| ≤ b) (l : 0 ≤ x) :
    x*(-b) ≤ x*c ∧ x*c ≤ x*b :=
  ⟨mul_le_mul_of_nonneg_left (abs_le.mp e).1 l,mul_le_mul_of_nonneg_left (abs_le.mp e).2 l⟩

def bern3 (x c0 c1 c2 c3 : ℝ) :=
  1*x^0*(1-x)^3*c0+
  3*x^1*(1-x)^2*c1+
  3*x^2*(1-x)^1*c2+
  1*x^3*(1-x)^0*c3

theorem bern3_bound {x b c0 c1 c2 c3 : ℝ} (l : 0 ≤ x) (r : x ≤ 1)
    (e0 : |c0| ≤ b)
    (e1 : |c1| ≤ b)
    (e2 : |c2| ≤ b)
    (e3 : |c3| ≤ b) :
    |bern3 x c0 c1 c2 c3| ≤ b := by
  have y : 0 ≤ 1-x := sub_nonneg.mpr r
  have m0 := weighted e0 (by positivity : (0:ℝ) ≤ 1*x^0*(1-x)^3)
  have m1 := weighted e1 (by positivity : (0:ℝ) ≤ 3*x^1*(1-x)^2)
  have m2 := weighted e2 (by positivity : (0:ℝ) ≤ 3*x^2*(1-x)^1)
  have m3 := weighted e3 (by positivity : (0:ℝ) ≤ 1*x^3*(1-x)^0)
  rw [bern3,abs_le]
  constructor <;> linarith only [m0,m1,m2,m3]

def bern5 (x c0 c1 c2 c3 c4 c5 : ℝ) :=
  1*x^0*(1-x)^5*c0+
  5*x^1*(1-x)^4*c1+
  10*x^2*(1-x)^3*c2+
  10*x^3*(1-x)^2*c3+
  5*x^4*(1-x)^1*c4+
  1*x^5*(1-x)^0*c5

theorem bern5_bound {x b c0 c1 c2 c3 c4 c5 : ℝ} (l : 0 ≤ x) (r : x ≤ 1)
    (e0 : |c0| ≤ b)
    (e1 : |c1| ≤ b)
    (e2 : |c2| ≤ b)
    (e3 : |c3| ≤ b)
    (e4 : |c4| ≤ b)
    (e5 : |c5| ≤ b) :
    |bern5 x c0 c1 c2 c3 c4 c5| ≤ b := by
  have y : 0 ≤ 1-x := sub_nonneg.mpr r
  have m0 := weighted e0 (by positivity : (0:ℝ) ≤ 1*x^0*(1-x)^5)
  have m1 := weighted e1 (by positivity : (0:ℝ) ≤ 5*x^1*(1-x)^4)
  have m2 := weighted e2 (by positivity : (0:ℝ) ≤ 10*x^2*(1-x)^3)
  have m3 := weighted e3 (by positivity : (0:ℝ) ≤ 10*x^3*(1-x)^2)
  have m4 := weighted e4 (by positivity : (0:ℝ) ≤ 5*x^4*(1-x)^1)
  have m5 := weighted e5 (by positivity : (0:ℝ) ≤ 1*x^5*(1-x)^0)
  rw [bern5,abs_le]
  constructor <;> linarith only [m0,m1,m2,m3,m4,m5]

def bern6 (x c0 c1 c2 c3 c4 c5 c6 : ℝ) :=
  1*x^0*(1-x)^6*c0+
  6*x^1*(1-x)^5*c1+
  15*x^2*(1-x)^4*c2+
  20*x^3*(1-x)^3*c3+
  15*x^4*(1-x)^2*c4+
  6*x^5*(1-x)^1*c5+
  1*x^6*(1-x)^0*c6

theorem bern6_bound {x b c0 c1 c2 c3 c4 c5 c6 : ℝ} (l : 0 ≤ x) (r : x ≤ 1)
    (e0 : |c0| ≤ b)
    (e1 : |c1| ≤ b)
    (e2 : |c2| ≤ b)
    (e3 : |c3| ≤ b)
    (e4 : |c4| ≤ b)
    (e5 : |c5| ≤ b)
    (e6 : |c6| ≤ b) :
    |bern6 x c0 c1 c2 c3 c4 c5 c6| ≤ b := by
  have y : 0 ≤ 1-x := sub_nonneg.mpr r
  have m0 := weighted e0 (by positivity : (0:ℝ) ≤ 1*x^0*(1-x)^6)
  have m1 := weighted e1 (by positivity : (0:ℝ) ≤ 6*x^1*(1-x)^5)
  have m2 := weighted e2 (by positivity : (0:ℝ) ≤ 15*x^2*(1-x)^4)
  have m3 := weighted e3 (by positivity : (0:ℝ) ≤ 20*x^3*(1-x)^3)
  have m4 := weighted e4 (by positivity : (0:ℝ) ≤ 15*x^4*(1-x)^2)
  have m5 := weighted e5 (by positivity : (0:ℝ) ≤ 6*x^5*(1-x)^1)
  have m6 := weighted e6 (by positivity : (0:ℝ) ≤ 1*x^6*(1-x)^0)
  rw [bern6,abs_le]
  constructor <;> linarith only [m0,m1,m2,m3,m4,m5,m6]

def bern10 (x c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : ℝ) :=
  1*x^0*(1-x)^10*c0+
  10*x^1*(1-x)^9*c1+
  45*x^2*(1-x)^8*c2+
  120*x^3*(1-x)^7*c3+
  210*x^4*(1-x)^6*c4+
  252*x^5*(1-x)^5*c5+
  210*x^6*(1-x)^4*c6+
  120*x^7*(1-x)^3*c7+
  45*x^8*(1-x)^2*c8+
  10*x^9*(1-x)^1*c9+
  1*x^10*(1-x)^0*c10

theorem bern10_bound {x b c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : ℝ} (l : 0 ≤ x) (r : x ≤ 1)
    (e0 : |c0| ≤ b)
    (e1 : |c1| ≤ b)
    (e2 : |c2| ≤ b)
    (e3 : |c3| ≤ b)
    (e4 : |c4| ≤ b)
    (e5 : |c5| ≤ b)
    (e6 : |c6| ≤ b)
    (e7 : |c7| ≤ b)
    (e8 : |c8| ≤ b)
    (e9 : |c9| ≤ b)
    (e10 : |c10| ≤ b) :
    |bern10 x c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10| ≤ b := by
  have y : 0 ≤ 1-x := sub_nonneg.mpr r
  have m0 := weighted e0 (by positivity : (0:ℝ) ≤ 1*x^0*(1-x)^10)
  have m1 := weighted e1 (by positivity : (0:ℝ) ≤ 10*x^1*(1-x)^9)
  have m2 := weighted e2 (by positivity : (0:ℝ) ≤ 45*x^2*(1-x)^8)
  have m3 := weighted e3 (by positivity : (0:ℝ) ≤ 120*x^3*(1-x)^7)
  have m4 := weighted e4 (by positivity : (0:ℝ) ≤ 210*x^4*(1-x)^6)
  have m5 := weighted e5 (by positivity : (0:ℝ) ≤ 252*x^5*(1-x)^5)
  have m6 := weighted e6 (by positivity : (0:ℝ) ≤ 210*x^6*(1-x)^4)
  have m7 := weighted e7 (by positivity : (0:ℝ) ≤ 120*x^7*(1-x)^3)
  have m8 := weighted e8 (by positivity : (0:ℝ) ≤ 45*x^8*(1-x)^2)
  have m9 := weighted e9 (by positivity : (0:ℝ) ≤ 10*x^9*(1-x)^1)
  have m10 := weighted e10 (by positivity : (0:ℝ) ≤ 1*x^10*(1-x)^0)
  rw [bern10,abs_le]
  constructor <;> linarith only [m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10]

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

def polyGLeft (a t : ℝ) :=
  bern3 ((10*a+2)/7)
    (bern6 (2*t)
        0 0 (-181153/24000000)
        (-46413171/4000000000) (-77105539/9000000000) (-8222039/3600000000)
        (10321899/3200000000))
    (bern6 (2*t)
        0 0 (-345989/48000000)
        (-67012393/6000000000) (-307210057/36000000000) (-22044841/7200000000)
        (1978123/1200000000))
    (bern6 (2*t)
        0 0 (-84133/12000000)
        (-105330281/9600000000) (-3924823/450000000) (-11522693/2880000000)
        (-660541/7680000000))
    (bern6 (2*t)
        0 0 (-66787/9600000)
        (-7049021/640000000) (-13157389/1440000000) (-2945789/576000000)
        (-996961/512000000))

theorem polyGLeft_identity (a t : ℝ) :
    polyG a t = polyGLeft a t := by
  simp only [polyGLeft,bern3,bern6,polyG,g,H,B,X,c,W,p,q,j,n]
  ring

theorem polyGLeft_bound {a t : ℝ} (h : Box a t) (cut : t ≤ 1/2) :
    |polyG a t| ≤ 0.0135 := by
  have i : 0 ≤ (10*a+2)/7 := by linarith [h.lo]
  have j : (10*a+2)/7 ≤ 1 := by linarith [h.hi]
  have l : 0 ≤ (2*t) := by linarith [h.zero]
  have r : (2*t) ≤ 1 := by linarith [h.one]
  rw [polyGLeft_identity,polyGLeft]
  apply bern3_bound i j <;> apply bern6_bound l r <;> norm_num

def polyGRight (a t : ℝ) :=
  bern3 ((10*a+2)/7)
    (bern6 (2*t-1)
        (10321899/3200000000) (125785247/14400000000) (484944859/36000000000)
        (53644577/4000000000) (19610171/4500000000) (-9720277/900000000)
        (-47229/6250000))
    (bern6 (2*t-1)
        (1978123/1200000000) (45782317/7200000000) (371061523/36000000000)
        (29687833/3000000000) (30367673/18000000000) (-18590663/1800000000)
        (-19383/100000000))
    (bern6 (2*t-1)
        (-660541/7680000000) (44109149/11520000000) (199810933/28800000000)
        (57255247/9600000000) (-13722821/7200000000) (-524629/45000000)
        (171031/40000000))
    (bern6 (2*t-1)
        (-996961/512000000) (2810507/2304000000) (20338759/5760000000)
        (1270227/640000000) (-8113133/1440000000) (-946421/72000000)
        (73983/8000000))

theorem polyGRight_identity (a t : ℝ) :
    polyG a t = polyGRight a t := by
  simp only [polyGRight,bern3,bern6,polyG,g,H,B,X,c,W,p,q,j,n]
  ring

theorem polyGRight_bound {a t : ℝ} (h : Box a t) (cut : 1/2 ≤ t) :
    |polyG a t| ≤ 0.0135 := by
  have i : 0 ≤ (10*a+2)/7 := by linarith [h.lo]
  have j : (10*a+2)/7 ≤ 1 := by linarith [h.hi]
  have l : 0 ≤ (2*t-1) := by linarith [h.zero]
  have r : (2*t-1) ≤ 1 := by linarith [h.one]
  rw [polyGRight_identity,polyGRight]
  apply bern3_bound i j <;> apply bern6_bound l r <;> norm_num

theorem Box.polyG_bound {a t : ℝ} (h : Box a t) :
    |polyG a t| ≤ 0.0135 :=
  (le_total t (1/2)).elim (polyGLeft_bound h) (polyGRight_bound h)

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

def polyALeft (a t : ℝ) :=
  bern5 ((10*a+2)/7)
    (bern10 (2*t)
        0 (-5874533/1000000000) (-33668579/3375000000)
        (-711240657127/57600000000000) (-3845539008967/300000000000000) (-24569939388937/2160000000000000)
        (-36075851790997/4320000000000000) (-61106500536053/13824000000000000) (-11289959991947/25920000000000000)
        (81268342409513/28800000000000000) (18682682796799/3840000000000000))
    (bern10 (2*t)
        0 (-56795613/10000000000) (-216157711/22500000000)
        (-2264507234311/192000000000000) (-217515113522669/18000000000000000) (-453416095934153/43200000000000000)
        (-1276984917600961/172800000000000000) (-477477820132397/138240000000000000) (119609836625251/259200000000000000)
        (1031959319021561/288000000000000000) (834251680058587/153600000000000000))
    (bern10 (2*t)
        0 (-110408123/20000000000) (-2511409691/270000000000)
        (-26094464261873/2304000000000000) (-164870022401759/14400000000000000) (-83993639966977/8640000000000000)
        (-451411820911123/69120000000000000) (-1426587957152267/552960000000000000) (106051019735213/82944000000000000)
        (492779203749833/115200000000000000) (730703290102037/122880000000000000))
    (bern10 (2*t)
        0 (-107920771/20000000000) (-2445276337/270000000000)
        (-10078541873491/921600000000000) (-20933631082903/1920000000000000) (-124918124992483/13824000000000000)
        (-318146959524221/55296000000000000) (-392734399348529/221184000000000000) (338209501967953/165888000000000000)
        (221679538157/45000000000000) (315926770573967/49152000000000000))
    (bern10 (2*t)
        0 (-10610859/2000000000) (-79824367/9000000000)
        (-81551210671/7680000000000) (-12020112044579/1152000000000000) (-11645858909299/1382400000000000)
        (-13928933218969/2764800000000000) (-22524038056163/22118400000000000) (45876936645883/16588800000000000)
        (12790652658217/2304000000000000) (67774397222707/9830400000000000))
    (bern10 (2*t)
        0 (-104951/20000000) (-9436049/1080000000)
        (-38219366423/3686400000000) (-462273006637/46080000000000) (-54395898359/6912000000000)
        (-965253464189/221184000000000) (-63091457723/221184000000000) (72220615103/20736000000000)
        (284645813123/46080000000000) (2897923053361/393216000000000))

theorem polyALeft_identity (a t : ℝ) :
    polyA a t = polyALeft a t := by
  simp only [polyALeft,bern5,bern10,polyA,g,A,b₁,P,L,H,B,X,c,W,p,q,j,n]
  ring

theorem polyALeft_bound {a t : ℝ} (h : Box a t) (cut : t ≤ 1/2) :
    |polyA a t| ≤ 0.016 := by
  have i : 0 ≤ (10*a+2)/7 := by linarith [h.lo]
  have j : (10*a+2)/7 ≤ 1 := by linarith [h.hi]
  have l : 0 ≤ (2*t) := by linarith [h.zero]
  have r : (2*t) ≤ 1 := by linarith [h.one]
  rw [polyALeft_identity,polyALeft]
  apply bern5_bound i j <;> apply bern10_bound l r <;> norm_num

def polyARight (a t : ℝ) :=
  bern5 ((10*a+2)/7)
    (bern10 (2*t-1)
        (18682682796799/3840000000000000) (24871487442809/3600000000000000) (31340069194903/4050000000000000)
        (2373356020770973/345600000000000000) (177308063580671/43200000000000000) (-5782263320713/25920000000000000)
        (-54741991885333/10800000000000000) (-23231569706233/2700000000000000) (-8549949770369/1012500000000000)
        (-530202433537/225000000000000) (9649380769/937500000000))
    (bern10 (2*t-1)
        (834251680058587/153600000000000000) (8385937924792561/1152000000000000000) (40715102570861873/5184000000000000000)
        (23068892904770881/3456000000000000000) (3072309927838099/864000000000000000) (-19133374678021/16200000000000000)
        (-1407152801977427/216000000000000000) (-575839238977877/54000000000000000) (-228752430096211/20250000000000000)
        (-13913961197689/2250000000000000) (411367159819/75000000000000))
    (bern10 (2*t-1)
        (730703290102037/122880000000000000) (7018315721531891/921600000000000000) (32987289810559693/4147200000000000000)
        (17949325271218691/2764800000000000000) (1055827149334717/345600000000000000) (-419711638265591/207360000000000000)
        (-666973329481901/86400000000000000) (-66148468990499/5400000000000000) (-859480930974659/64800000000000000)
        (-30369858434713/3600000000000000) (133898854551/40000000000000))
    (bern10 (2*t-1)
        (315926770573967/49152000000000000) (2922902782027361/368640000000000000) (13344231068686483/1658880000000000000)
        (6982914821817641/1105920000000000000) (714427988267879/276480000000000000) (-14451996340421/5184000000000000)
        (-604421624830507/69120000000000000) (-465190427236199/34560000000000000) (-5873361115181/405000000000000)
        (-1685281677821/180000000000000) (41749878947/12000000000000))
    (bern10 (2*t-1)
        (67774397222707/9830400000000000) (607315073277661/73728000000000000) (2699666426850113/331776000000000000)
        (679977475026773/110592000000000000) (59265768473747/27648000000000000) (-14427023494459/4147200000000000)
        (-66381609269611/6912000000000000) (-98978335437709/6912000000000000) (-78018617009179/5184000000000000)
        (-2598779247113/288000000000000) (55533453563/9600000000000))
    (bern10 (2*t-1)
        (2897923053361/393216000000000) (25251513760543/2949120000000000) (109528829151959/13271040000000000)
        (13302657285547/2211840000000000) (484582810649/276480000000000) (-337997491121/82944000000000)
        (-354849510491/34560000000000) (-4087113198847/276480000000000) (-3076373472487/207360000000000)
        (-84188582429/11520000000000) (1335530973/128000000000))

theorem polyARight_identity (a t : ℝ) :
    polyA a t = polyARight a t := by
  simp only [polyARight,bern5,bern10,polyA,g,A,b₁,P,L,H,B,X,c,W,p,q,j,n]
  ring

theorem polyARight_bound {a t : ℝ} (h : Box a t) (cut : 1/2 ≤ t) :
    |polyA a t| ≤ 0.016 := by
  have i : 0 ≤ (10*a+2)/7 := by linarith [h.lo]
  have j : (10*a+2)/7 ≤ 1 := by linarith [h.hi]
  have l : 0 ≤ (2*t-1) := by linarith [h.zero]
  have r : (2*t-1) ≤ 1 := by linarith [h.one]
  rw [polyARight_identity,polyARight]
  apply bern5_bound i j <;> apply bern10_bound l r <;> norm_num

theorem Box.polyA_bound {a t : ℝ} (h : Box a t) :
    |polyA a t| ≤ 0.016 :=
  (le_total t (1/2)).elim (polyALeft_bound h) (polyARight_bound h)

end ClosedSimilarity.Endpoint

#print axioms ClosedSimilarity.Endpoint.Box.polyG_bound
#print axioms ClosedSimilarity.Endpoint.Box.polyA_bound
