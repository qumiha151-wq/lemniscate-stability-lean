import Migration.Carrier.MovingDensity.LogarithmicBounds

/-! # Factorial bounds for the varying weights and the radius action on the Banach data space -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingDensity

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
variable {g : Data} {n : ℕ}
variable {A B k : ℝ} {i j : ℕ} {y : ℝ → State} {z : ℝ → Data}
variable {a b : ℝ} {g₁ g₂ : ℝ → ℂ}

/-- A factorial estimate at the origin, with size N and inverse radius B. -/
structure Control (g : ℝ → ℂ) (N B : ℝ) : Prop where
  pos : 0≤N
  rate : 0≤B
  smooth : ContDiffAt ℝ ∞ g 0
  bound : ∀ n, ‖iteratedDeriv n g 0‖ ≤ major N B n

theorem major_mono (u : 0≤N) (v : N≤K) (p : 0≤A) (q : A≤B) (n : ℕ) :
    major N A n ≤ major K B n :=
  mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p q n) (Nat.cast_nonneg _))
    v u (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (p.trans q) _))

namespace Control

theorem mono (h : Control g₁ N A) (v : N≤K) (q : A≤B) : Control g₁ K B :=
  ⟨h.pos.trans v,h.rate.trans q,h.smooth,fun n =>
    (h.bound n).trans (major_mono h.pos v h.rate q n)⟩

theorem const (v : ℂ) (p : 0≤A) : Control (fun _ => v) ‖v‖ A := by
  refine ⟨norm_nonneg _,p,contDiffAt_const,fun n => ?_⟩
  rw [iteratedDeriv_const]
  split
  · subst n
    simp [major]
  · rw [norm_zero]
    exact major_nonneg (norm_nonneg _) p _

theorem add (h : Control g₁ N A) (k : Control g₂ K A) :
    Control (fun t => g₁ t+g₂ t) (N+K) A := by
  refine ⟨add_nonneg h.pos k.pos,h.rate,h.smooth.add k.smooth,fun n => ?_⟩
  have e : (n:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  rw [iteratedDeriv_fun_add (h.smooth.of_le e) (k.smooth.of_le e),major,mul_add]
  exact (norm_add_le _ _).trans (add_le_add (h.bound n) (k.bound n))

theorem mul (h : Control g₁ N A) (k : Control g₂ K B) :
    Control (fun t => g₁ t*g₂ t) (N*K) (A+B) := by
  refine ⟨mul_nonneg h.pos k.pos,add_nonneg h.rate k.rate,h.smooth.mul k.smooth,fun n => ?_⟩
  have e : (n:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  change ‖iteratedDeriv n (g₁*g₂) 0‖ ≤ _
  rw [iteratedDeriv_mul (h.smooth.of_le e) (k.smooth.of_le e),
    major,add_pow,Finset.mul_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i t => ?_)
  have r : i≤n := Nat.le_of_lt_succ (Finset.mem_range.mp t)
  rw [norm_mul,norm_mul,Complex.norm_natCast]
  have l := h.pos
  have m := h.rate
  have b := k.rate
  have c := k.pos
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (h.bound i) (Nat.cast_nonneg _))
    (k.bound (n-i)) (norm_nonneg _) (by unfold major; positivity))
  have s : (i.factorial:ℝ)*(n-i).factorial ≤ n.factorial := by
    have a : 1 ≤ (n.choose i:ℝ) := by exact_mod_cast Nat.choose_pos r
    have z : (n.choose i:ℝ)*i.factorial*(n-i).factorial=n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial r
    rw [←z,mul_assoc]
    exact le_mul_of_one_le_left (by positivity) a
  unfold major
  calc
    _ = i.factorial * ((n-i).factorial:ℝ) * (A^i*B^(n-i)*(n.choose i:ℝ))*(N*K) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s
      (by positivity)) (by positivity)

end Control

end

/-! ## The same relative derivative bounds for every positive affine function of thickness and its inverse -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
variable {g : Data} {n : ℕ}
variable {A B k : ℝ} {i j : ℕ} {y : ℝ → State} {z : ℝ → Data}
variable {a b : ℝ} {g₁ g₂ : ℝ → ℂ}

def factor (a b : ℝ) (t : ℝ) : ℂ := ↑(a+b*exp t)

theorem factor_smooth (a b : ℝ) : ContDiff ℝ ∞ (factor a b) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul Real.contDiff_exp))

@[simp] theorem factor_zero (a b : ℝ) : factor a b 0 = ↑(a+b) := by simp [factor]

theorem factor_pos (p : 0≤a) (q : 0<b) (t : ℝ) : factor a b t≠0 := by
  unfold factor
  exact_mod_cast (show 0<a+b*exp t by positivity).ne'

theorem factor_jet (a b : ℝ) (h : n≠0) : iteratedDeriv n (factor a b) 0 = ↑b := by
  have v : factor a b = fun t => (↑(a+b):ℂ) + changeBy 1 t • (b:ℂ) := by
    funext t
    simp only [factor,changeBy,one_mul,Complex.real_smul]
    push_cast
    ring
  have c : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  rw [v,iteratedDeriv_fun_add (g:=fun t => changeBy 1 t • (b:ℂ)) contDiffAt_const
    (((change_smooth 1).contDiffAt.smul contDiffAt_const).of_le c),
    iteratedDeriv_const,if_neg h,zero_add]
  change iteratedDeriv n (fun t => changeBy 1 t • (b:ℂ)) 0 = _
  rw [iteratedDeriv_smul_const ((change_smooth 1).contDiffAt.of_le c),change_jet,
    if_neg h,one_pow,one_smul]

theorem factor_control (p : 0≤a) (q : 0≤b) : Control (factor a b) (a+b) 1 := by
  refine ⟨add_nonneg p q,zero_le_one,(factor_smooth a b).contDiffAt,fun n => ?_⟩
  by_cases e : n=0
  · subst n
    rw [iteratedDeriv_zero,factor_zero,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg p q)]
    simp [major]
  rw [factor_jet a b e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg q,
    major,one_pow,mul_one]
  exact (le_add_of_nonneg_left p).trans (le_mul_of_one_le_left
    (add_nonneg p q) (by exact_mod_cast Nat.factorial_pos n))

theorem reciprocal_control (p : 0≤a) (q : 0<b) :
    Control (fun t => (factor a b t)⁻¹) (a+b)⁻¹ 16 := by
  let z := factor a b
  let v : ℝ → ℂ := z⁻¹
  have s : ContDiffAt ℝ ∞ z 0 := (factor_smooth a b).contDiffAt
  have u : ContDiffAt ℝ ∞ v 0 := s.inv (factor_pos p q 0)
  have r : 0<a+b := by positivity
  have v0 : ‖z 0‖=a+b := by rw [show z=factor a b from rfl,factor_zero,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos r]
  refine ⟨by positivity,by norm_num,u,?_⟩
  change ∀ n, ‖iteratedDeriv n v 0‖≤major (a+b)⁻¹ 16 n
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n=0
    · subst n
      simp [v,v0,major]
    have idn : z*v = (fun _ => (1:ℂ)) := funext (fun t => mul_inv_cancel₀ (factor_pos p q t))
    have t : (n:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have g := iteratedDeriv_mul (s.of_le t) (u.of_le t)
    rw [idn,iteratedDeriv_const,if_neg e,Finset.sum_range_succ',Nat.choose_zero_right,Nat.cast_one,
      one_mul,iteratedDeriv_zero,Nat.sub_zero] at g
    symm at g
    rw [add_comm,←eq_neg_iff_add_eq_zero] at g
    apply le_of_mul_le_mul_left _ r
    conv_lhs => lhs; rw [←v0]
    rw [←norm_mul,g,norm_neg]
    have f := major_sum (N:=(a+b)⁻¹) (by positivity) (L:=1) le_rfl
      (B:=16) (by norm_num) (k:=1) zero_le_one (by norm_num) n
    simp only [one_pow,one_mul] at f
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (f.trans (by
      linarith [major_nonneg (inv_nonneg.mpr r.le) (by norm_num : (0:ℝ)≤16) n])) r.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have l := Finset.mem_range.mp hi
    rw [norm_mul,norm_mul,Complex.norm_natCast,show z=factor a b from rfl,
      factor_jet a b (Nat.succ_ne_zero i),Complex.norm_real,Real.norm_eq_abs,abs_of_pos q,
      mul_left_comm (a+b),←mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left p) (Nat.cast_nonneg _))
      (ih _ (by omega)) (norm_nonneg _) (by positivity)

end

/-! ## The radius is an invertible affine operator on symmetric data -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
variable {g : Data} {n : ℕ}
variable {A B k : ℝ} {i j : ℕ} {y : ℝ → State} {z : ℝ → Data}
variable {a b : ℝ} {g₁ g₂ : ℝ → ℂ}

def absolute : BC := BoundedContinuousFunction.ofNormedAddCommGroup
  (fun x => ↑|sin x|) (Complex.continuous_ofReal.comp continuous_sin.abs) 1
  (fun x => by rw [Complex.norm_real,Real.norm_eq_abs,abs_abs]; exact abs_sin_le_one x)

def sinRow : Data →L[ℂ] Inputs :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.mul ℂ BC absolute).comp
      ((ContinuousLinearMap.proj i).comp dataSpace.subtypeL)

theorem sinRow_mem (f : Data) : sinRow f ∈ dataSpace := by
  intro i
  change Parity i.sign (fun x => (↑|sin x|:ℂ)*f.val i x)
  exact ⟨fun x => by rw [sin_add_two_pi,(symmetry_data f i).per x],
    fun x => by rw [sin_pi_sub,(symmetry_data f i).flip,mul_left_comm]⟩

def weight (d : ℝ) : Data →L[ℂ] Data :=
  sinRow.codRestrict dataSpace sinRow_mem + (d:ℂ) • ContinuousLinearMap.id ℂ Data

theorem weight_apply (d : ℝ) (f : Data) (i : Row) (x : ℝ) :
    (weight d f).val i x = (R d x:ℂ)*f.val i x := by
  change (↑|sin x|:ℂ)*f.val i x+(d:ℂ)*f.val i x = _
  rw [R,Complex.ofReal_add,add_mul]

theorem weight_unit (p : 0<d) : (weight d).IsInvertible := by
  have z (x : ℝ) : (R d x:ℂ)≠0 := by exact_mod_cast (Rpos p x).ne'
  have inj : Function.Injective (weight d) := by
    intro f g e
    apply Subtype.ext
    funext i
    apply BoundedContinuousFunction.ext
    intro x
    have b := congrArg (fun h : Data => h.val i x) e
    rw [weight_apply,weight_apply] at b
    exact mul_left_cancel₀ (z x) b
  have sur : Function.Surjective (weight d) := by
    intro f
    let v (i : Row) (x : ℝ) := f.val i x/(R d x:ℂ)
    have r (i : Row) : Parity i.sign (v i) := by
      constructor
      · intro x
        simp only [v,R,(symmetry_data f i).per x,sin_add_two_pi]
      · intro x
        simp only [v,R,(symmetry_data f i).flip x,sin_pi_sub,mul_div_assoc]
    have u (i : Row) : Continuous (v i) :=
      (f.val i).continuous.div
        (Complex.continuous_ofReal.comp (continuous_sin.abs.add continuous_const)) z
    choose B _ h using fun i => Chart.data_bound (r i) (u i)
    let g : Data := ⟨fun i => BoundedContinuousFunction.ofNormedAddCommGroup
      (v i) (u i) (B i) (h i),r⟩
    refine ⟨g,Subtype.ext ?_⟩
    funext i
    apply BoundedContinuousFunction.ext
    intro x
    rw [weight_apply]
    exact mul_div_cancel₀ _ (z x)
  exact ⟨ContinuousLinearEquiv.ofBijective (weight d)
    (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr sur),rfl⟩

theorem unweight_apply (p : 0<d) (f : Data) (i : Row) (x : ℝ) :
    ((weight d).inverse f).val i x = (R d x:ℂ)⁻¹*f.val i x := by
  have e : weight d ((weight d).inverse f)=f := by
    obtain ⟨b,h⟩ := weight_unit p
    rw [←h,ContinuousLinearMap.inverse_equiv]
    exact b.apply_symm_apply f
  have z : (R d x:ℂ)≠0 := by exact_mod_cast (Rpos p x).ne'
  conv_rhs => rhs; rw [←e,weight_apply]
  rw [inv_mul_cancel_left₀ z]

end

/-! ## Supremum-norm smoothness of multiplication, division and the coordinate readouts -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
variable {g : Data} {n : ℕ}
variable {A B k : ℝ} {i j : ℕ} {y : ℝ → State} {z : ℝ → Data}
variable {a b : ℝ} {g₁ g₂ : ℝ → ℂ}

theorem weight_smooth (d : ℝ) :
    ContDiff ℝ ∞ (fun t => weight (d*exp t)) := by
  have h : ContDiff ℝ ∞ (fun t => path d t) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Real.contDiff_exp)
  have u {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (e : E) :
      ContDiff ℝ ∞ (fun t => path d t • e) :=
    ((ContinuousLinearMap.toSpanSingleton ℂ e).restrictScalars ℝ).contDiff.comp h
  exact contDiff_const.add (u (ContinuousLinearMap.id ℂ Data))

theorem unweight_smooth (p : 0<d) :
    ContDiffAt ℝ ∞ (fun t => (weight (d*exp t)).inverse) 0 := by
  have h : ContDiffAt ℂ ∞ ContinuousLinearMap.inverse (weight (d*exp 0)) := by
    rw [exp_zero,mul_one]
    exact (weight_unit p).contDiffAt_map_inverse
  exact (h.restrict_scalars ℝ).comp (f:=fun t => weight (d*exp t))
    0 (weight_smooth d).contDiffAt

def readData (i : Row) (x : ℝ) : Data →L[ℂ] ℂ := (coordinate i x).comp dataSpace.subtypeL

def readState (i : Slot) (x : ℝ) : State →L[ℂ] ℂ := (coordinate i x).comp space.subtypeL

theorem data_jet (h : ContDiffAt ℝ ∞ z 0) (i : Row) (x : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t => (z t).val i x) 0 = (iteratedDeriv n z 0).val i x :=
  map_jet (readData i x) h n

theorem state_jet (h : ContDiffAt ℝ ∞ y 0) (i : Slot) (x : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t => (y t).val i x) 0 = (iteratedDeriv n y 0).val i x :=
  map_jet (readState i x) h n

end

end MovingDensity

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingDensity.Control.mul
#print axioms MigrationGeometry.Carrier.MovingDensity.factor_control
#print axioms MigrationGeometry.Carrier.MovingDensity.reciprocal_control
#print axioms MigrationGeometry.Carrier.MovingDensity.weight_unit
#print axioms MigrationGeometry.Carrier.MovingDensity.unweight_apply
#print axioms MigrationGeometry.Carrier.MovingDensity.weight_smooth
#print axioms MigrationGeometry.Carrier.MovingDensity.unweight_smooth
#print axioms MigrationGeometry.Carrier.MovingDensity.data_jet
#print axioms MigrationGeometry.Carrier.MovingDensity.state_jet
