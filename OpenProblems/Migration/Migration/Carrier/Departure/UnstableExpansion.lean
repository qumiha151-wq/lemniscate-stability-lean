import Migration.Carrier.Departure.CellRemainder

/-! # A convergent real solution of the nonlinear cell equation in power series -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Departure

section

open Frequency CellFourier Wiener
variable {j k l : ℕ} {A B C δ d : ℝ} {F G : Profile}

theorem amplitude_ball {T : Space → Profile} (h : 0 ≤ δ) (l : B*δ ≤ 1/2)
    (a : ∀ X, ‖X‖ ≤ δ → Budget j (T X) (B*δ*δ))
    (b : ∀ X Y, ‖X‖ ≤ δ → ‖Y‖ ≤ δ → Budget j (T X - T Y) (B*δ*dist X Y)) :
    ∃ X : Space, ‖X‖ ≤ δ ∧ ‖X‖ ≤ B*δ^2 ∧ Space.val j X = T X := by
  let K := Metric.closedBall (0:Space) δ
  have : CompleteSpace K := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  have : Nonempty K := ⟨⟨0,Metric.mem_closedBall_self h⟩⟩
  have u (x : K) : ‖x.val‖ ≤ δ := by simpa using Metric.mem_closedBall.mp x.property
  have v (x : K) := a _ (u x)
  have d (x : K) : Space.encode j (T x.val) ∈ K := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (Space.encode_size (v x)).trans (mul_le_of_le_one_left h (by linarith))
  let G : K → K := fun x => ⟨_,d x⟩
  have k : ContractingWith (1/2) G := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (Space.encode j (T x.val)) (Space.encode j (T y.val)) ≤ _ * dist x.val y.val
    rw [dist_eq_norm,← Space.encode_sub (v x) (v y)]
    push_cast
    exact (Space.encode_size (b _ _ (u x) (u y))).trans (mul_le_mul_of_nonneg_right l dist_nonneg)
  let x := ContractingWith.fixedPoint G k
  have e : G x = x := k.fixedPoint_isFixedPt
  have r : Space.val j x.val = T x.val :=
    (congrArg (fun y : K => Space.val j y.val) e).symm.trans (Space.decode (v x))
  refine ⟨_,u x,Space.read_bound j _ ?_,r⟩
  rw [r,sq,← mul_assoc]
  exact v x

end

/-! ## The first coefficient is the normalized unstable eigenfunction -/

section

open Frequency CellFourier Wiener
variable {j k l : ℕ} {A B C δ d : ℝ} {F G : Profile}

open Modulation Modulation.Vertical
variable (x : ℝ) (q : RealJet)

variable {V : Jet} (p : V.Negative Jet.ground)
  (D : JacobiBasis 0) (i : Fin 6)

def seed (V : Jet) (x : ℝ) : RealJet := entries V x (growth*V.v x)

theorem first_mode (p : V.Negative Jet.ground) : linear x (seed V x) = 0 := by
  change growth*V.v x + V.J x = 0
  rw [p.eqn,growth]
  ring

theorem chain_regular {f g : ℝ → ℝ} (d : ∀ x, HasDerivAt f (g x) x)
    (s : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ g :=
  (show deriv f = g from funext fun x => (d x).deriv) ▸ smooth_deriv s

include p in
theorem seed_regular : SmoothCell (fun x => Complex.ofReal (select (seed V x) i)) := by
  have b := Jet.periodic_d V.dv p.per
  have c := Jet.periodic_d V.du b
  have e := Jet.periodic_d V.dw c
  have g := Jet.periodic_d V.dz e
  have l := chain_regular V.dv p.smooth
  have m := chain_regular V.du l
  have n := chain_regular V.dw m
  have o := chain_regular V.dz n
  constructor
  · intro x
    apply congrArg Complex.ofReal
    fin_cases i
    · exact p.per x
    · exact b x
    · exact c x
    · exact e x
    · exact g x
    exact congrArg (growth*·) (p.per x)
  apply Complex.ofRealCLM.contDiff.comp
    (f:=fun x => select (seed V x) i)
  fin_cases i
  · exact p.smooth
  · exact l
  · exact m
  · exact n
  · exact o
  exact contDiff_const.mul p.smooth

include p in
theorem seed_bound (j : ℕ) :
    ∃ M, 0 ≤ M ∧ Limits j (fun y => seed V y.2) M := by
  choose a h v using fun i => row_known (seed_regular p i) j
  refine ⟨∑ i, a i,Finset.sum_nonneg (fun i _ => h i),fun i => ?_⟩
  exact (Budget.only_row (v i)).mono (Finset.single_le_sum (f:=a)
    (fun m _ => h m) (Finset.mem_univ _))

end

/-! ## An unstable mode plus the higher-order response -/

section

open Frequency CellFourier Wiener
variable {j k l : ℕ} {A B C δ d : ℝ} {F G : Profile}

open Modulation Modulation.Vertical
variable (x : ℝ) (q : RealJet)

variable {V : Jet} (p : V.Negative Jet.ground)
  (D : JacobiBasis 0) (i : Fin 6)

variable (j : ℕ) (X Y : Space) {M : ℝ} (u : Limits j (fun y => seed V y.2) M)

def branch (D : JacobiBasis 0) (j : ℕ) (V : Jet) (δ : ℝ) (X : Space) (y : Point) :=
  ((y.1:ℝ)*δ) • seed V y.2 + (y.1:ℝ)^2 • state D j X y

theorem select_plus (u v : RealJet) : select (u+v) i = select u i + select v i := by
  fin_cases i <;> rfl

theorem select_scale (u : RealJet) (t : ℝ) : select (t • u) i = t * select u i := by
  fin_cases i <;> rfl

theorem higher_part {Z : Point → RealJet} (t : Limits j Z A) :
    Order j 1 (fun y => (y.1:ℝ)^2 • Z y) A := by
  intro i
  have w := (Budget.variable_bound j).mul (t i)
  rw [one_mul] at w
  refine ⟨_,w,?_⟩
  funext y
  simp only [select_scale,Complex.ofReal_mul,Pi.mul_apply,pow_one,var,sq,mul_assoc]

theorem branch_sub (V : Jet) (δ : ℝ) :
    branch D j V δ X - branch D j V δ Y =
    fun y => (y.1:ℝ)^2 • state D j (X-Y) y := by
  funext y
  simp only [Pi.sub_apply,branch,state_sub,smul_sub,add_sub_add_left_eq_sub]

include u in
theorem branch_size (v : ‖X‖ ≤ δ) : Order j 1 (branch D j V δ X) ((M+cost j)*δ) := by
  have d := (norm_nonneg _).trans v
  have t := (state_limits D j X)
  intro i
  have r := (u i).scalar (δ:ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg d,mul_comm] at r
  have a : Flat j 1 (fun y => Complex.ofReal (select (((y.1:ℝ)*δ) • seed V y.2) i)) (M*δ) := by
    refine ⟨_,r,?_⟩
    funext y
    simp only [select_scale,Complex.ofReal_mul,Pi.mul_apply,pow_one,var,mul_assoc]
  have l := higher_part j t i
  simp only [branch,select_plus,Complex.ofReal_add]
  rw [add_mul]
  exact (a.add l).mono (add_le_add le_rfl (mul_le_mul_of_nonneg_left v (cost_pos j).le))

include u in
theorem branch_pair (v : ‖X‖ ≤ δ) (w : ‖Y‖ ≤ δ) :
    Usable j δ (dist X Y) (M+cost j) (branch D j V δ X) (branch D j V δ Y) := by
  refine ⟨branch_size D j X u v,branch_size D j Y u w,?_⟩
  rw [branch_sub,dist_eq_norm]
  intro i
  exact (higher_part j (state_limits D j (X-Y)) i).mono (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (u 0).nn) (norm_nonneg _))

include u in
theorem branch_null (v : ‖X‖ ≤ δ) :
    Usable j δ δ (M+cost j) (branch D j V δ X) 0 := by
  have b := branch_size D j X u v
  refine ⟨b,?_,by rwa [sub_zero]⟩
  intro i
  have t := (b i).nn
  have h : (fun y : Point => Complex.ofReal (select ((0 : Point → RealJet) y) i)) = 0 := by
    funext _
    fin_cases i <;> simp [select]
  rw [h]
  exact (Flat.zero j 1).mono t

end

/-! ## Cancellation of the full polynomial by the real projection of the fixed point -/

section

open Frequency CellFourier Wiener
variable {j k l : ℕ} {A B C δ d : ℝ} {F G : Profile}

open Modulation Modulation.Vertical
variable (x : ℝ) (q : RealJet)

variable {V : Jet} (p : V.Negative Jet.ground)
  (D : JacobiBasis 0) (i : Fin 6)

variable (j : ℕ) (X Y : Space) {M : ℝ} (u : Limits j (fun y => seed V y.2) M)

theorem linear_mix (a b : ℝ) (u v : RealJet) :
    linear x (a • u + b • v) = a*linear x u + b*linear x v := by
  simp only [linear,jacReal,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

include p in
theorem branch_linear (δ : ℝ) (y : Point) :
    first (branch D j V δ X) y = ((y.1:ℝ)^2:ℝ)*(Space.val j X y).re := by
  simp only [first,branch,linear_mix,first_mode _ p,mul_zero,zero_add,state_equation]
  push_cast
  rfl

theorem residual_real (P : Point → RealJet) (y : Point) :
    (((residual P y).re:ℂ)) = residual P y := by
  simp only [residual,force,first,check,Pi.inv_apply,Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,var,
    ← Complex.ofReal_pow,← Complex.ofReal_inv,← Complex.ofReal_sub,← Complex.ofReal_mul,
    Complex.ofReal_re]

include p in
theorem branch_equation (h : Space.val j X = -residual (branch D j V δ X)) :
    force (branch D j V δ X) = 0 := by
  let P := branch D j V δ X
  have e (y : Point) : ((Space.val j X y).re:ℂ) = -(residual P y) := by
    rw [h,Pi.neg_apply,Complex.neg_re,Complex.ofReal_neg,residual_real]
  funext y
  have w : first P y = var y^2 * -(residual P y) := by
    rw [← e]
    unfold P
    rw [branch_linear p,var,Complex.ofReal_pow]
  change force P y = 0
  simp only [residual,Pi.mul_apply,Pi.sub_apply,Pi.inv_apply,Pi.pow_apply,mul_neg,
    mul_inv_cancel_left₀ (pow_ne_zero 2 (var_ne y))] at w
  linear_combination w

end

/-! ## A convergent unstable expansion with a quadratic correction and no vanishing tangent -/

section

open Frequency CellFourier Wiener
variable {j k l : ℕ} {A B C δ d : ℝ} {F G : Profile}

open Modulation Modulation.Vertical
variable (x : ℝ) (q : RealJet)

variable {V : Jet} (p : V.Negative Jet.ground)
  (D : JacobiBasis 0) (i : Fin 6)

variable (j : ℕ) (X Y : Space) {M : ℝ} (u : Limits j (fun y => seed V y.2) M)

structure Exact (D : JacobiBasis 0) (j : ℕ) (V : Jet) (δ : ℝ) (X : Space) : Prop where
  small : ‖X‖ ≤ δ
  equation : force (branch D j V δ X) = 0
  safe : ∀ y, ‖(base + normalMap y.2 (branch D j V δ X y)).1 - 1‖ ≤ 1/18

include p in
theorem convergent_branch :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ),
      ∃ X, Exact D j V δ X ∧ ‖X‖ ≤ B*δ^2 := by
  obtain ⟨M,_,r⟩ := seed_bound p j
  obtain ⟨K,B,_,b,s⟩ := quadratic_estimate j (M+cost j)
  have a (R : ℝ) {t : ℝ} (l : 0 < t) : ∀ᶠ δ in 𝓝[>] (0:ℝ), R*δ ≤ t := by
    have u : Tendsto (fun δ : ℝ => R*δ) (𝓝[>] 0) (𝓝 (R*0)) :=
      tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
    exact u.eventually_le_const (by simpa)
  refine ⟨B,b,?_⟩
  filter_upwards [self_mem_nhdsWithin,a 1 zero_lt_one,
    a B (show (0:ℝ) < 1/2 by norm_num),a K (show (0:ℝ) < 1/18 by norm_num)] with δ v w l c
  have d : 0 ≤ δ := (show 0 < δ from v).le
  rw [one_mul] at w
  let T := fun X => -residual (branch D j V δ X)
  have i (X) (t : ‖X‖ ≤ δ) := s d w d (branch_null D j X r t)
  have m (X) (t : ‖X‖ ≤ δ) : Budget j (T X) (B*δ*δ) := by
    have z := (i X t).1
    rw [residual_zero,sub_zero] at z
    exact z.neg
  have e (X Y) (t : ‖X‖ ≤ δ) (u : ‖Y‖ ≤ δ) :
      Budget j (T X - T Y) (B*δ*dist X Y) := by
    have z := (s d w dist_nonneg (branch_pair D j X Y r t u)).1.neg
    unfold T
    rw [neg_sub_neg,← neg_sub]
    exact z
  obtain ⟨X,z,k,g⟩ := amplitude_ball d l m e
  exact ⟨X,⟨z,branch_equation p D j X g,fun y => ((i X z).2 y).trans c⟩,k⟩

theorem oriented_branch (j : ℕ) :
    ∃ (D : JacobiBasis 0) (V : Jet) (B : ℝ), V.Negative Jet.ground ∧
      mass V.v = 1 ∧ V.jump < 0 ∧ 0 ≤ B ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ X, Exact D j V δ X ∧ ‖X‖ ≤ B*δ^2 := by
  obtain ⟨D⟩ := jacobi_basis zero_band
  obtain ⟨_,V,p,_,_,m,w,_⟩ := Jet.ground_state
  obtain ⟨B,b,t⟩ := convergent_branch p D j
  exact ⟨D,V,B,p,m,w,b,t⟩

end

end Departure

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Departure.amplitude_ball
#print axioms MigrationGeometry.Carrier.Departure.first_mode
#print axioms MigrationGeometry.Carrier.Departure.seed_regular
#print axioms MigrationGeometry.Carrier.Departure.seed_bound
#print axioms MigrationGeometry.Carrier.Departure.branch_pair
#print axioms MigrationGeometry.Carrier.Departure.branch_null
#print axioms MigrationGeometry.Carrier.Departure.branch_linear
#print axioms MigrationGeometry.Carrier.Departure.residual_real
#print axioms MigrationGeometry.Carrier.Departure.branch_equation
#print axioms MigrationGeometry.Carrier.Departure.convergent_branch
#print axioms MigrationGeometry.Carrier.Departure.oriented_branch
