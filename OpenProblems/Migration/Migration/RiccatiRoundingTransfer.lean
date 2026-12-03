import Migration.RiccatiRounding

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding

/-- Pointwise enclosure about a rounded value. -/
structure Value where
  actual : ℝ
  center : ℝ
  cap : ℝ
  radius : ℝ
  cap_bound : |center|≤cap
  error_bound : |actual-center|≤radius

def Value.plus (x y : Value) : Value where
  actual := x.actual+y.actual
  center := x.center+y.center
  cap := x.cap+y.cap
  radius := x.radius+y.radius
  cap_bound := (abs_add_le ..).trans (add_le_add x.cap_bound y.cap_bound)
  error_bound := by
    rw [show x.actual+y.actual-(x.center+y.center)=(x.actual-x.center)+(y.actual-y.center) by ring]
    exact (abs_add_le ..).trans (add_le_add x.error_bound y.error_bound)

def Value.times (x y : Value) : Value where
  actual := x.actual*y.actual
  center := x.center*y.center
  cap := x.cap*y.cap
  radius := x.cap*y.radius+y.cap*x.radius+x.radius*y.radius
  cap_bound := by
    rw [abs_mul]
    exact mul_le_mul x.cap_bound y.cap_bound (abs_nonneg _) ((abs_nonneg _).trans x.cap_bound)
  error_bound := product_error x.cap_bound y.cap_bound x.error_bound y.error_bound

def Value.negate (x : Value) : Value where
  actual := -x.actual
  center := -x.center
  cap := x.cap
  radius := x.radius
  cap_bound := by simpa using x.cap_bound
  error_bound := by
    rw [show -x.actual- -x.center= -(x.actual-x.center) by ring,abs_neg]
    exact x.error_bound

def Value.scaled (k : ℝ) (hk : 0≤k) (x : Value) : Value where
  actual := k*x.actual
  center := k*x.center
  cap := k*x.cap
  radius := k*x.radius
  cap_bound := by rw [abs_mul,abs_of_nonneg hk]; exact mul_le_mul_of_nonneg_left x.cap_bound hk
  error_bound := by rw [←mul_sub,abs_mul,abs_of_nonneg hk]; exact mul_le_mul_of_nonneg_left x.error_bound hk

def Value.square (x : Value) := x.times x
def Value.fourth (x : Value) := x.square.square

/-- The constant terms of the two diagonal entries cancel in the error. -/
def delta0 (v w j dc b : Value) :=
  ((((w.square.scaled 3 (by norm_num)).plus ((v.times j).scaled (7/2) (by norm_num))).plus
    (v.fourth.scaled (5/4) (by norm_num))).plus dc).plus b.square.negate
def delta1 (v da b a : Value) :=
  ((((v.square.scaled (5/2) (by norm_num)).negate).plus da).plus
    (b.scaled 2 (by norm_num))).plus a.square.negate
def deltaX (db c b a : Value) := (db.plus c).plus (b.times a).negate

def agrees (L : ℕ) (b : Bound) (z : Value) := z.cap=(b.center:ℝ)/L ∧ z.radius=(b.error:ℝ)/L

theorem diagonal0_error (r : Row) (h : 0<r.denominator) (v w j dc b : Value)
    (hv : agrees r.denominator r.v v) (hw : agrees r.denominator r.w w)
    (hj : agrees r.denominator r.j j) (hd : agrees r.denominator r.dc dc)
    (hb : agrees r.denominator r.b b) :
    |riccati00 v.actual w.actual j.actual dc.actual b.actual-
      riccati00 v.center w.center j.center dc.center b.center| ≤
      r.error0/(40*(r.denominator:ℝ)^4) := by
  have hn : (r.denominator:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt h
  have q := (delta0 v w j dc b).error_bound
  simp only [delta0,Value.plus,Value.scaled,Value.negate,Value.fourth,Value.square,Value.times] at q
  rw [hv.1,hv.2,hw.1,hw.2,hj.1,hj.2,hd.2,hb.1,hb.2] at q
  convert q using 1
  · congr 1; unfold riccati00; ring
  · simp only [Row.error0,mulError,pow4Error,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
    ring

theorem diagonal1_error (r : Row) (h : 0<r.denominator) (v da b a : Value)
    (hv : agrees r.denominator r.v v) (hd : agrees r.denominator r.da da)
    (hb : agrees r.denominator r.b b) (ha : agrees r.denominator r.a a) :
    |riccati11 v.actual da.actual b.actual a.actual-riccati11 v.center da.center b.center a.center| ≤
      r.error1/(40*(r.denominator:ℝ)^4) := by
  have hn : (r.denominator:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt h
  have q := (delta1 v da b a).error_bound
  simp only [delta1,Value.plus,Value.scaled,Value.negate,Value.square,Value.times] at q
  rw [hv.1,hv.2,hd.2,hb.2,ha.1,ha.2] at q
  convert q using 1
  · congr 1; unfold riccati11; ring
  · simp only [Row.error1,mulError,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
    ring

theorem cross_error (r : Row) (h : 0<r.denominator) (db c b a : Value)
    (he : agrees r.denominator r.db db) (hc : agrees r.denominator r.c c)
    (hb : agrees r.denominator r.b b) (ha : agrees r.denominator r.a a) :
    |riccati01 db.actual c.actual b.actual a.actual-riccati01 db.center c.center b.center a.center| ≤
      r.errorX/(40*(r.denominator:ℝ)^4) := by
  have hn : (r.denominator:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt h
  have q := (deltaX db c b a).error_bound
  simp only [deltaX,Value.plus,Value.negate,Value.times] at q
  rw [he.2,hc.2,hb.1,hb.2,ha.1,ha.2] at q
  convert q using 1
  · congr 1
  · simp only [Row.errorX,mulError,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp

theorem covered_real (r : Row) {n e : ℕ} (h : 0<r.denominator) (hc : r.covered n e) :
    (n:ℝ)/(40*(F:ℝ)^4)+(e:ℝ)/(40*(r.denominator:ℝ)^4)+
    (r.normX:ℝ)/(40*(F:ℝ)^4)+(r.errorX:ℝ)/(40*(r.denominator:ℝ)^4) ≤
    (r.charge:ℝ)/MixedCertificate.scale := by
  have hl : (0:ℝ)<r.denominator := by exact_mod_cast h
  have hf : (0:ℝ)<F := by norm_num [F]
  have hs : (0:ℝ)<MixedCertificate.scale := by norm_num [MixedCertificate.scale]
  have hc' : (((n:ℝ)+r.normX)*(r.denominator:ℝ)^4+((e:ℝ)+r.errorX)*(F:ℝ)^4)*
      MixedCertificate.scale ≤ (r.charge:ℝ)*40*(F:ℝ)^4*(r.denominator:ℝ)^4 := by exact_mod_cast hc
  calc _ = ((((n:ℝ)+r.normX)*(r.denominator:ℝ)^4+((e:ℝ)+r.errorX)*(F:ℝ)^4)/
        (40*(F:ℝ)^4*(r.denominator:ℝ)^4)) := by field_simp; ring
       _ ≤ _ := (div_le_div_iff₀ (by positivity) hs).2 (by linarith only [hc'])

theorem matrix_margin (r : Row) (hr : r.passes=true) (v w j c b a dc db da : Value)
    (hv : agrees r.denominator r.v v) (hw : agrees r.denominator r.w w)
    (hj : agrees r.denominator r.j j) (hc : agrees r.denominator r.c c)
    (hb : agrees r.denominator r.b b) (ha : agrees r.denominator r.a a)
    (hd : agrees r.denominator r.dc dc) (he : agrees r.denominator r.db db)
    (hf : agrees r.denominator r.da da)
    (center0 : |riccati00 v.center w.center j.center dc.center b.center-1/40|≤
      (r.norm0:ℝ)/(40*(F:ℝ)^4))
    (center1 : |riccati11 v.center da.center b.center a.center-1/40|≤
      (r.norm1:ℝ)/(40*(F:ℝ)^4))
    (centerX : |riccati01 db.center c.center b.center a.center|≤
      (r.normX:ℝ)/(40*(F:ℝ)^4)) :
    1/40-(r.charge:ℝ)/MixedCertificate.scale+|riccati01 db.actual c.actual b.actual a.actual|≤
      riccati00 v.actual w.actual j.actual dc.actual b.actual ∧
    1/40-(r.charge:ℝ)/MixedCertificate.scale+|riccati01 db.actual c.actual b.actual a.actual|≤
      riccati11 v.actual da.actual b.actual a.actual := by
  have ok := of_decide_eq_true (show decide _ = true from hr)
  obtain ⟨hp,h₀,h₁⟩ : 0<r.denominator ∧ r.covered r.norm0 r.error0 ∧ r.covered r.norm1 r.error1 := ok
  have d₀ := diagonal0_error r hp v w j dc b hv hw hj hd hb
  have d₁ := diagonal1_error r hp v da b a hv hf hb ha
  have dX := cross_error r hp db c b a he hc hb ha
  have x := abs_sub_le (riccati01 db.actual c.actual b.actual a.actual) (riccati01 db.center c.center b.center a.center) 0
  simp only [sub_zero] at x
  constructor
  · linarith only [covered_real r hp h₀,(abs_le.mp center0).1,(abs_le.mp d₀).1,x,dX,centerX]
  · linarith only [covered_real r hp h₁,(abs_le.mp center1).1,(abs_le.mp d₁).1,x,dX,centerX]

end MigrationGeometry.NormalJacobi.Rounding
#print axioms MigrationGeometry.NormalJacobi.Rounding.diagonal0_error
#print axioms MigrationGeometry.NormalJacobi.Rounding.matrix_margin
