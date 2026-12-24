import Migration.Carrier.FieldAlgebra.MovingWeights

/-! # Uniform Fourier estimates on the correction ball -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace CorrectionEstimates

section
open TimeFourier TimeAlgebra SpectralData FieldAlgebra
open TimeSynthesis (LogBound upper lower)
open SlowHeat.Parameters RegularCorrection
variable {N κ A B C D K L t q a b c d u v r s : ℝ} {k J j ℓ : ℕ}
variable {X Y : ℝ → ℝ} {x y : Solution} {F G H : Field} {m : SlowHeat.Band}
variable {f g h : Solution → Field}

structure Estimate (k : ℕ) (N : ℝ) (ℓ : ℕ) (r A B : ℝ) (f : Solution → Field) : Prop where
  bound : ∀ x : Solution, ‖x‖≤r → Size k N ℓ A (f x)
  change : ∀ x y : Solution, ‖x‖≤r → ‖y‖≤r → Size k N ℓ (B*‖x-y‖) (f x-f y)

namespace Estimate

theorem mono (p : Estimate k N ℓ r A B f) (i : A≤C) (j : B≤D) :
    Estimate k N ℓ r C D f :=
  ⟨fun x u => (p.bound x u).mono i,fun x y u v =>
    (p.change x y u v).mono (mul_le_mul_of_nonneg_right j (norm_nonneg _))⟩

theorem congr (p : Estimate k N ℓ r A B f) (e : ∀ x, ‖x‖≤r → f x=g x) :
    Estimate k N ℓ r A B g :=
  ⟨fun x u => e x u ▸ p.bound x u,fun x y u v => by
    rw [← e x u,← e y v]; exact p.change x y u v⟩

theorem const (p : Size k N ℓ A F) (r : ℝ) : Estimate k N ℓ r A 0 (fun _ => F) :=
  ⟨fun _ _ => p,fun _ _ _ _ => by rw [zero_mul,sub_self]; exact Size.zero _ _ _⟩

theorem add (p : Estimate k N ℓ r A B f) (t : Estimate k N ℓ r C D g) :
    Estimate k N ℓ r (A+C) (B+D) (f+g) := by
  refine ⟨fun x i => (p.bound x i).add (t.bound x i),fun x y i j => ?_⟩
  simp only [Pi.add_apply,add_mul]
  rw [show f x+g x-(f y+g y)=f x-f y+(g x-g y) by abel]
  exact (p.change x y i j).add (t.change x y i j)

theorem sub (p : Estimate k N ℓ r A B f) (t : Estimate k N ℓ r C D g) :
    Estimate k N ℓ r (A+C) (B+D) (f-g) := by
  refine ⟨fun x i => (p.bound x i).sub (t.bound x i),fun x y i j => ?_⟩
  simp only [Pi.sub_apply,add_mul]
  rw [show f x-g x-(f y-g y)=f x-f y-(g x-g y) by abel]
  exact (p.change x y i j).sub (t.change x y i j)

theorem smul (p : Estimate k N ℓ r A B f) (z : ℝ) :
    Estimate k N ℓ r (|z| * A) (|z| * B) (z • f) := by
  refine ⟨fun x i => (p.bound x i).smul z,fun x y i j => ?_⟩
  rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,mul_assoc]
  exact (p.change x y i j).smul _

theorem lift (p : Estimate k N 0 r A B f) (ℓ : ℕ) : Estimate k N ℓ r A B f :=
  ⟨fun x i => (p.bound x i).raise ℓ,fun x y i j => (p.change x y i j).raise ℓ⟩

theorem act (p : Estimate k N ℓ r A B f) (t : Acts k N C F) (j : ℓ≤2 := by decide) :
    Estimate k N ℓ r (C*A) (C*B) (fun x => F*f x) := by
  refine ⟨fun x i => t.apply j (p.bound x i),fun x y i w => ?_⟩
  rw [← mul_sub,mul_assoc]
  exact t.apply j (p.change x y i w)

end Estimate

end

/-! ## Finite differences of products and the two scalar nonlinearities -/

section
open TimeFourier TimeAlgebra SpectralData FieldAlgebra
open TimeSynthesis (LogBound upper lower)
open SlowHeat.Parameters RegularCorrection
variable {N κ A B C D K L t q a b c d u v r s : ℝ} {k J j ℓ : ℕ}
variable {X Y : ℝ → ℝ} {x y : Solution} {F G H : Field} {m : SlowHeat.Band}
variable {f g h : Solution → Field}

namespace Estimate

variable [w : Valid k N]

theorem mul (p : Estimate k N 0 r A B f) (t : Estimate k N ℓ r C D g) (j : ℓ≤2 := by decide) :
    Estimate k N ℓ r (factor k N*A*C) (factor k N*(A*D+B*C)) (f*g) := by
  refine ⟨fun x i => (p.bound x i).mul (t.bound x i) j,fun x y i m => ?_⟩
  have e : (f*g) x-(f*g) y=f x*(g x-g y)+(f x-f y)*g y := by
    simp only [Pi.mul_apply]; ring
  rw [e]
  exact (((p.bound x i).mul (t.change x y i m) j).add
    ((p.change x y i m).mul (t.bound y m) j)).mono (by apply le_of_eq; ring)

theorem sqrt (p : Estimate k N 0 r A B f) (u : factor k N*A ≤ 1/4) :
    Estimate k N 0 r (2*A) (2*B) (fun x => root (f x)) := by
  refine ⟨fun x i => (p.bound x i).sqrt u,fun x y i j => ?_⟩
  rw [mul_assoc]
  exact (p.bound x i).root_change (p.bound y j) u (p.change x y i j)

theorem inverse (p : Estimate k N 0 r A B f) (u : factor k N*A ≤ 1/2) :
    Estimate k N 0 r (2*A) (4*B) (fun x => recip (f x)) := by
  refine ⟨fun x i => (p.bound x i).reciprocal u,fun x y i j => ?_⟩
  rw [mul_assoc]
  exact (p.bound x i).recip_change (p.bound y j) u (p.change x y i j)

theorem output (k : ℕ) (N r : ℝ) [w : Valid k N] (i : SpectralData.Part) :
    Estimate k N (degree i) r r 1 (field k N i) :=
  ⟨fun x h => (field_size _ x).mono h,fun x y _ _ => by rw [one_mul]; exact field_change _ _ _⟩

end Estimate

end

/-! ## Uniform powers of N with logarithmic losses over all heat bands -/

section
open TimeFourier TimeAlgebra SpectralData FieldAlgebra
open TimeSynthesis (LogBound upper lower)
open SlowHeat.Parameters RegularCorrection
variable {N κ A B C D K L t q a b c d u v r s : ℝ} {k J j ℓ : ℕ}
variable {X Y : ℝ → ℝ} {x y : Solution} {F G H : Field} {m : SlowHeat.Band}
variable {f g h : Solution → Field}

abbrev Family := ℝ → SlowHeat.Band → Solution → Field
abbrev Coefficient := ℝ → SlowHeat.Band → Field

/-- At fixed k and κ the same logarithmic factor may be used for all heat bands
and all points of the correction ball. The exponents for value and variation
are kept separate. -/
def Uniform (k : ℕ) (κ : ℝ) (ℓ : ℕ) (a b : ℝ) (P : Family) : Prop :=
  ∃ X, LogBound X ∧ ∀ᶠ N in atTop, ∀ m : SlowHeat.Band, m.m=count N →
    Estimate k N ℓ (radius N κ) (X N*N^a) (X N*N^b) (P N m)

def Coeff (k : ℕ) (a : ℝ) (W : Coefficient) : Prop :=
  ∃ X, LogBound X ∧ ∀ᶠ N in atTop, ∀ m : SlowHeat.Band, m.m=count N →
    Acts k N (X N*N^a) (W N m)

def Fixed (k ℓ : ℕ) (a : ℝ) (W : Coefficient) : Prop :=
  ∃ X, LogBound X ∧ ∀ᶠ N in atTop, ∀ m : SlowHeat.Band, m.m=count N →
    Size k N ℓ (X N*N^a) (W N m)

def frozen (W : Coefficient) : Family := fun N m _ => W N m

theorem eventually_nonneg (p : LogBound X) : ∀ᶠ N in atTop, 0≤X N := by
  obtain ⟨_,_,_,e⟩ := p
  exact e.mono fun _ h => h.1

theorem power_le (n : 1≤N) (x : 0≤A) (i : a≤b) :
    A*N^a ≤ A*N^b := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le n i) x

theorem combine (n : 1≤N) (x : 0≤A) (y : 0≤B) (i : a≤c) (j : b≤c) :
    A*N^a + B*N^b ≤ (A+B)*N^c := by
  rw [add_mul]
  exact add_le_add (power_le n x i) (power_le n y j)

theorem multiply (n : 1≤N) (x : 0≤A) (y : 0≤B) (i : a+b≤c) :
    A*N^a*(B*N^b) ≤ A*B*N^c := by
  refine le_trans ?_ (power_le n (mul_nonneg x y) i)
  rw [rpow_add (zero_lt_one.trans_le n)]
  exact le_of_eq (by ring)

variable {P Q T : Family} {W U : Coefficient}

theorem Fixed.uniform (p : Fixed k ℓ a W) (κ b : ℝ) :
    Uniform k κ ℓ a b (frozen W) := by
  obtain ⟨X,x,w⟩ := p
  refine ⟨X,x,?_⟩
  filter_upwards [w,eventually_nonneg x,eventually_gt_atTop 0] with N n t h
  exact fun m g => (Estimate.const (n m g) _).mono le_rfl (by positivity)

theorem Uniform.origin (p : Uniform k κ ℓ a b P) :
    Fixed k ℓ a (fun N m => P N m 0) := by
  obtain ⟨X,x,w⟩ := p
  refine ⟨X,x,?_⟩
  filter_upwards [w,eventually_gt_atTop 0] with N n i
  exact fun m g => (n m g).bound 0 (by simpa using (radius_pos i κ).le)

theorem Uniform.mono (p : Uniform k κ ℓ a b P) (i : a≤c) (j : b≤d) :
    Uniform k κ ℓ c d P := by
  obtain ⟨X,x,w⟩ := p
  refine ⟨X,x,?_⟩
  filter_upwards [w,eventually_nonneg x,eventually_ge_atTop 1] with N n t h
  exact fun m g => (n m g).mono (power_le h t i) (power_le h t j)

end

/-! ## Linear combinations and multiplication by nondecaying coefficients -/

section
open TimeFourier TimeAlgebra SpectralData FieldAlgebra
open TimeSynthesis (LogBound upper lower)
open SlowHeat.Parameters RegularCorrection
variable {N κ A B C D K L t q a b c d u v r s : ℝ} {k J j ℓ : ℕ}
variable {X Y : ℝ → ℝ} {x y : Solution} {F G H : Field} {m : SlowHeat.Band}
variable {f g h : Solution → Field}
variable {P Q T : Family} {W U : Coefficient}

namespace Uniform

theorem congr (p : Uniform k κ ℓ a b P)
    (e : ∀ᶠ N in atTop, ∀ m : SlowHeat.Band, m.m=count N →
       ∀ x, ‖x‖≤radius N κ → P N m x=Q N m x) : Uniform k κ ℓ a b Q := by
  obtain ⟨X,x,w⟩ := p
  refine ⟨X,x,?_⟩
  filter_upwards [w,e] with N n i
  exact fun m g => (n m g).congr (i m g)

theorem lift (p : Uniform k κ 0 a b P) (ℓ : ℕ) : Uniform k κ ℓ a b P := by
  obtain ⟨X,x,w⟩ := p
  exact ⟨X,x,w.mono fun _ n m g => (n m g).lift _⟩

theorem add (p : Uniform k κ ℓ a b P) (t : Uniform k κ ℓ a b Q) :
    Uniform k κ ℓ a b (P+Q) := by
  obtain ⟨X,x,w⟩ := p
  obtain ⟨Y,y,z⟩ := t
  refine ⟨_,x.add y,?_⟩
  filter_upwards [w,z] with N n i m g
  simpa only [Pi.add_apply,add_mul] using (n m g).add (i m g)

theorem sub (p : Uniform k κ ℓ a b P) (t : Uniform k κ ℓ a b Q) :
    Uniform k κ ℓ a b (P-Q) := by
  obtain ⟨X,x,w⟩ := p
  obtain ⟨Y,y,z⟩ := t
  refine ⟨_,x.add y,?_⟩
  filter_upwards [w,z] with N n i m g
  simpa only [Pi.sub_apply,add_mul] using (n m g).sub (i m g)

theorem smul (p : Uniform k κ ℓ a b P) (z : ℝ) : Uniform k κ ℓ a b (z • P) := by
  obtain ⟨X,x,w⟩ := p
  refine ⟨_,(LogBound.const (abs_nonneg z)).mul x,?_⟩
  filter_upwards [w] with N n m g
  simpa only [Pi.smul_apply,mul_assoc] using (n m g).smul z

theorem act (p : Uniform k κ ℓ a b P) (t : Coeff k c W) (i : c+a≤u) (j : c+b≤v)
    (l : ℓ≤2 := by decide) : Uniform k κ ℓ u v (frozen W*P) := by
  obtain ⟨X,x,w⟩ := p
  obtain ⟨Y,y,z⟩ := t
  refine ⟨_,y.mul x,?_⟩
  filter_upwards [w,z,eventually_nonneg x,eventually_nonneg y,eventually_ge_atTop 1]
    with N n b h₁ h₂ h m g
  exact ((n m g).act (b m g) l).mono (multiply h h₂ h₁ i) (multiply h h₂ h₁ j)

theorem byCoeff (p : Uniform k κ ℓ a b P) (t : Coeff k 0 W) (j : ℓ≤2 := by decide) :
    Uniform k κ ℓ a b (frozen W * P) := p.act t (by simp) (by simp) j

end Uniform

end

/-! ## Product rules and the powers paid for reading solution components -/

section
open TimeFourier TimeAlgebra SpectralData FieldAlgebra
open TimeSynthesis (LogBound upper lower)
open SlowHeat.Parameters RegularCorrection
variable {N κ A B C D K L t q a b c d u v r s : ℝ} {k J j ℓ : ℕ}
variable {X Y : ℝ → ℝ} {x y : Solution} {F G H : Field} {m : SlowHeat.Band}
variable {f g h : Solution → Field}
variable {P Q T : Family} {W U : Coefficient}

variable [hk : Fact (2≤k)]

theorem Uniform.mul (p : Uniform k κ 0 a b P) (t : Uniform k κ ℓ c d Q)
    (i : a+c≤u) (j : a+d≤v) (l : b+c≤v) (h : ℓ≤2 := by decide) :
    Uniform k κ ℓ u v (P*Q) := by
  obtain ⟨X,x,w⟩ := p
  obtain ⟨Y,y,z⟩ := t
  have f := x.mul y
  refine ⟨_,(LogBound.factor_bound k).mul (f.add f),?_⟩
  filter_upwards [w,z,eventually_nonneg x,eventually_nonneg y,eventually_ge_atTop 2]
    with N e r m n o M b
  let _ : Valid k N := ⟨o,hk.out⟩
  have a₁ := le_trans (by norm_num : (1:ℝ)≤2) o
  have a₂ := (factor_pos k o).le
  apply ((e M b).mul (r M b) h).mono
  · rw [mul_assoc (factor k N),mul_assoc (factor k N)]
    apply mul_le_mul_of_nonneg_left _ a₂
    exact (multiply a₁ m n i).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg m n)) (rpow_pos_of_pos (zero_lt_two.trans_le o) _).le)
  rw [mul_assoc (factor k N) (X N*Y N + _),add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (multiply a₁ m n j) (multiply a₁ m n l)) a₂

def floorPower (κ : ℝ) := -1-(7/2)*κ
def ballPower (κ : ℝ) := floorPower κ-κ/4

theorem power_radius (p : 0<N) (κ : ℝ) : radius N κ=N^(ballPower κ) := by
  rw [radius,gain,base,←rpow_add p,ballPower,floorPower,sub_eq_add_neg _ (κ/4)]

def readField (k : ℕ) (i : SpectralData.Part) : Family :=
  fun N _ => field k N i

theorem read_bound (k : ℕ) [h : Fact (2≤k)] (κ : ℝ) (i : SpectralData.Part) :
    Uniform k κ (degree i) (ballPower κ) 0 (readField k i) := by
  refine ⟨_,LogBound.const zero_le_one,?_⟩
  filter_upwards [eventually_ge_atTop 2] with N n m _
  let _ : Valid k N := ⟨n,h.out⟩
  rw [one_mul,rpow_zero,one_mul,← power_radius (zero_lt_two.trans_le n)]
  exact Estimate.output _ _ _ _

end

/-! ## Negative exponents imply smallness throughout the correction ball -/

section
open TimeFourier TimeAlgebra SpectralData FieldAlgebra
open TimeSynthesis (LogBound upper lower)
open SlowHeat.Parameters RegularCorrection
variable {N κ A B C D K L t q a b c d u v r s : ℝ} {k J j ℓ : ℕ}
variable {X Y : ℝ → ℝ} {x y : Solution} {F G H : Field} {m : SlowHeat.Band}
variable {f g h : Solution → Field}
variable {P Q T : Family} {W U : Coefficient}

theorem small_factor (h : LogBound X) (k : ℕ) (p : a<0) :
    ∀ᶠ N in atTop, factor k N*(X N*N^a) ≤ 1/4 := by
  have t := ((LogBound.const (by norm_num : (0:ℝ)≤4)).mul ((LogBound.factor_bound k).mul h)).absorb p
  filter_upwards [t] with N z
  rw [rpow_zero] at z
  linarith

theorem Uniform.small [w : Fact (2≤k)] (h : Uniform k κ 0 a b P) (p : a<0) :
    ∀ᶠ N in atTop, ∀ m : SlowHeat.Band, m.m=count N →
      ∀ x : Solution, ‖x‖≤radius N κ → ∀ t q, |P N m x t q|≤1/4 := by
  obtain ⟨X,e,h⟩ := h
  filter_upwards [h,small_factor e k p,eventually_ge_atTop 2] with N n i j m g x u t q
  let _ : Valid k N := ⟨j,w.out⟩
  exact (((n m g).bound x u).point t q).trans i

def sqrtPart (P : Family) : Family := fun N m x => root (P N m x)
def invPart (P : Family) : Family := fun N m x => recip (P N m x)

variable [w : Fact (2≤k)]

theorem Uniform.sqrt (h : Uniform k κ 0 a b P) (p : a<0) :
    Uniform k κ 0 a b (sqrtPart P) := by
  obtain ⟨X,e,h⟩ := h
  refine ⟨_,(LogBound.const (by norm_num : (0:ℝ)≤2)).mul e,?_⟩
  filter_upwards [h,small_factor e k p,eventually_ge_atTop 2] with N n i j m g
  let _ : Valid k N := ⟨j,w.out⟩
  rw [mul_assoc,mul_assoc]
  exact (n m g).sqrt i

theorem Uniform.inv (h : Uniform k κ 0 a b P) (p : a<0) :
    Uniform k κ 0 a b (invPart P) := by
  obtain ⟨X,e,h⟩ := h
  refine ⟨_,(LogBound.const (by norm_num : (0:ℝ)≤4)).mul e,?_⟩
  filter_upwards [h,small_factor e k p,eventually_ge_atTop 2,eventually_nonneg e]
    with N n i j t m g
  let _ : Valid k N := ⟨j,w.out⟩
  have z := zero_lt_two.trans_le j
  rw [mul_assoc,mul_assoc]
  exact ((n m g).inverse (by linarith)).mono (mul_le_mul_of_nonneg_right (by norm_num)
    (by positivity)) le_rfl

end

/-! ## Static cutoffs and products of time-dependent multipliers -/

section
open TimeFourier TimeAlgebra SpectralData FieldAlgebra
open TimeSynthesis (LogBound upper lower)
open SlowHeat.Parameters RegularCorrection
variable {N κ A B C D K L t q a b c d u v r s : ℝ} {k J j ℓ : ℕ}
variable {X Y : ℝ → ℝ} {x y : Solution} {F G H : Field} {m : SlowHeat.Band}
variable {f g h : Solution → Field}
variable {P Q T : Family} {W U : Coefficient}

def spatial (X : ℝ → ℝ) : Coefficient := fun _ _ _ q => X q

namespace Coeff

theorem of_acts (h : ∀ᶠ N in atTop, ∀ m : SlowHeat.Band, m.m=count N → Acts k N A (W N m))
    (p : 0≤A) : Coeff k 0 W := by
  refine ⟨_,LogBound.const p,?_⟩
  simpa only [rpow_zero,mul_one] using h

theorem space (k : ℕ) (h : Continuous X) (t : ∀ q, |X q|≤A) : Coeff k 0 (spatial X) :=
  of_acts (Eventually.of_forall fun _ _ _ => Acts.space k _ h t) ((abs_nonneg _).trans (t 0))

theorem one (k : ℕ) : Coeff k 0 1 :=
  of_acts (A:=1) (Eventually.of_forall fun _ _ _ => Acts.one _ _) zero_le_one

theorem sine (k : ℕ) : Coeff k 0 (spatial sin) := space k continuous_sin abs_sin_le_one
theorem cosine (k : ℕ) : Coeff k 0 (spatial cos) := space k continuous_cos abs_cos_le_one

theorem mono (p : Coeff k a W) (i : a≤c) : Coeff k c W := by
  obtain ⟨X,x,w⟩ := p
  refine ⟨X,x,?_⟩
  filter_upwards [w,eventually_nonneg x,eventually_ge_atTop 1] with N n t h m g
  exact (n m g).mono (power_le h t i)

theorem add (p : Coeff k a W) (t : Coeff k a U) : Coeff k a (W+U) := by
  obtain ⟨X,x,w⟩ := p
  obtain ⟨Y,y,z⟩ := t
  refine ⟨_,x.add y,?_⟩
  filter_upwards [w,z] with N n i m g
  rw [add_mul]
  exact (n m g).add (i m g)

theorem sub (p : Coeff k a W) (t : Coeff k a U) : Coeff k a (W-U) := by
  obtain ⟨X,x,w⟩ := p
  obtain ⟨Y,y,z⟩ := t
  refine ⟨_,x.add y,?_⟩
  filter_upwards [w,z] with N n i m g
  rw [add_mul]
  exact (n m g).sub (i m g)

theorem mul (p : Coeff k a W) (t : Coeff k b U) (i : a+b≤c) : Coeff k c (W*U) := by
  obtain ⟨X,x,w⟩ := p
  obtain ⟨Y,y,z⟩ := t
  refine ⟨_,x.mul y,?_⟩
  filter_upwards [w,z,eventually_nonneg x,eventually_nonneg y,eventually_ge_atTop 1]
    with N n h u v r m g
  exact ((n m g).mul (h m g)).mono (multiply r u v i)

end Coeff

theorem Fixed.coeff [w : Fact (2≤k)] (h : Fixed k 0 a W) : Coeff k a W := by
  obtain ⟨X,z,t⟩ := h
  refine ⟨_,(LogBound.factor_bound k).mul z,?_⟩
  filter_upwards [t,eventually_ge_atTop 2] with N n i m g
  let _ : Valid k N := ⟨i,w.out⟩
  rw [mul_assoc]
  exact (n m g).acts

end

/-! ## Fixed input bounds at the origin of the ball -/

section
open TimeFourier TimeAlgebra SpectralData FieldAlgebra
open TimeSynthesis (LogBound upper lower)
open SlowHeat.Parameters RegularCorrection
variable {N κ A B C D K L t q a b c d u v r s : ℝ} {k J j ℓ : ℕ}
variable {X Y : ℝ → ℝ} {x y : Solution} {F G H : Field} {m : SlowHeat.Band}
variable {f g h : Solution → Field}
variable {P Q T : Family} {W U : Coefficient}

namespace Fixed

theorem mono (p : Fixed k ℓ a W) (i : a≤c) : Fixed k ℓ c W :=
  ((p.uniform 0 0).mono i le_rfl).origin

theorem congr (p : Fixed k ℓ a W)
    (e : ∀ᶠ N in atTop, ∀ m : SlowHeat.Band, m.m=count N → W N m=U N m) :
    Fixed k ℓ a U := by
  obtain ⟨X,x,w⟩ := p
  refine ⟨X,x,?_⟩
  filter_upwards [w,e] with N n i m g
  rw [← i m g]; exact n m g

theorem zero (k ℓ : ℕ) (a : ℝ) : Fixed k ℓ a 0 := by
  refine ⟨_,LogBound.const (le_refl (0:ℝ)),Eventually.of_forall fun N _ _ => ?_⟩
  rw [zero_mul]; exact Size.zero _ _ _

theorem lift (p : Fixed k 0 a W) (ℓ : ℕ) : Fixed k ℓ a W :=
  ((p.uniform 0 0).lift ℓ).origin

theorem add (p : Fixed k ℓ a W) (q : Fixed k ℓ a U) : Fixed k ℓ a (W+U) :=
  ((p.uniform 0 0).add (q.uniform 0 0)).origin

theorem sub (p : Fixed k ℓ a W) (q : Fixed k ℓ a U) : Fixed k ℓ a (W-U) :=
  ((p.uniform 0 0).sub (q.uniform 0 0)).origin

theorem smul (p : Fixed k ℓ a W) (z : ℝ) : Fixed k ℓ a (z • W) :=
  ((p.uniform 0 0).smul z).origin

theorem act (p : Fixed k ℓ a W) (q : Coeff k b U) (i : b+a≤c) (j : ℓ≤2 := by decide) :
    Fixed k ℓ c (U*W) := ((p.uniform 0 0).act q i (le_refl _) j).origin

theorem byCoeff (p : Fixed k ℓ a W) (q : Coeff k 0 U) (j : ℓ≤2 := by decide) :
    Fixed k ℓ a (U*W) := p.act q (by simp) j

variable [hk : Fact (2≤k)]

theorem mul (p : Fixed k 0 a W) (q : Fixed k ℓ b U) (i : a+b≤c) (j : ℓ≤2 := by decide) :
    Fixed k ℓ c (W*U) := q.act p.coeff i j

theorem sqrt (p : Fixed k 0 a W) (i : a<0) : Fixed k 0 a (fun N m => root (W N m)) :=
  ((p.uniform 0 0).sqrt i).origin

theorem inv (p : Fixed k 0 a W) (i : a<0) : Fixed k 0 a (fun N m => recip (W N m)) :=
  ((p.uniform 0 0).inv i).origin

end Fixed

end

end CorrectionEstimates

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Estimate.const
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Estimate.add
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Estimate.sub
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Estimate.act
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Estimate.mul
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Estimate.sqrt
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Estimate.inverse
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Estimate.output
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.combine
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.multiply
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Fixed.uniform
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Uniform.origin
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Uniform.mono
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Uniform.congr
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Uniform.add
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Uniform.sub
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Uniform.smul
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Uniform.act
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Uniform.mul
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.power_radius
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.read_bound
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.small_factor
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Uniform.small
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Uniform.sqrt
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Uniform.inv
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Coeff.space
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Coeff.mul
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Fixed.coeff
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Fixed.act
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Fixed.mul
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Fixed.sqrt
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Fixed.inv
