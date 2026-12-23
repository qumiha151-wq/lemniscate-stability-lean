import Migration.Carrier.SlowHeat.ExtendedThickness

/-! # All logarithmic time derivatives from the exact total variation of the monotone past -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace SlowHeat

section
open Finset
variable {i j m : ℕ} {q t r D e : ℝ}
variable {f : ℝ → ℝ} {x H : ℝ} {J k : ℕ}

def logOf (f : ℝ → ℝ) := fun x => Real.log (f x)

theorem differentiated_balance (p : ∀ x, 0 < f x)
    (s : ContDiff ℝ (k+1) f) (x : ℝ) :
    iteratedDeriv (k+1) f x =
      (∑ i ∈ range k, (k.choose i : ℝ) * iteratedDeriv (i+1) (logOf f) x *
        iteratedDeriv (k-i) f x) +
      iteratedDeriv (k+1) (logOf f) x * f x := by
  have d := s.differentiable (by simp)
  have a : deriv f = deriv (logOf f) * f := by
    funext t
    have w : HasDerivAt (logOf f) (deriv f t / f t) t :=
      (d t).hasDerivAt.log (p _).ne'
    rw [Pi.mul_apply,w.deriv,div_mul_cancel₀ _ (p _).ne']
  have c : ContDiff ℝ k (deriv (logOf f)) :=
    (contDiff_succ_iff_deriv.mp (s.log (fun y => (p _).ne'))).2.2
  have b : ContDiff ℝ k f := s.of_le (by simp)
  rw [iteratedDeriv_succ',a,iteratedDeriv_mul c.contDiffAt b.contDiffAt,sum_range_succ]
  simp only [iteratedDeriv_succ',Nat.choose_self,Nat.cast_one,one_mul,tsub_self,
    iteratedDeriv_zero]

end

/-! ## One relative derivative estimate for arbitrary positive functions -/

section
open Finset
variable {i j m : ℕ} {q t r D e : ℝ}
variable {f : ℝ → ℝ} {x H : ℝ} {J k : ℕ}

/-- A local estimate with a common relative scale and a possibly much smaller
control for the first derivative. -/
structure AtScale (C : ℕ → ℝ) (J : ℕ) (f : ℝ → ℝ) (x H R : ℝ) : Prop where
  pos : ∀ y, 0 < f y
  smooth : ContDiff ℝ J f
  nonneg : 0≤H
  value : 0≤R
  high : ∀ i, i+1≤J → |iteratedDeriv (i+1) f x| ≤ C (i+1) * H^i * R
  rel : ∀ i, 0 < i → i≤J → |iteratedDeriv i f x| ≤ C i * H^i * f x

theorem log_bound (C : ℕ → ℝ) (c : ∀ i, 0<C i) (k : ℕ) :
    ∃ A : ℝ, 0<A ∧ ∀ {J : ℕ} {f : ℝ → ℝ} {x H R : ℝ}, k+1≤J → AtScale C J f x H R →
      |iteratedDeriv (k+1) (logOf f) x| * f x ≤ A * H^k * R := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    choose! A a b using ih
    let L := fun i => (k.choose i:ℝ) * A i * C (k-i)
    have l (i) (v : i ∈ range k) : 0 ≤ L i :=
      mul_nonneg (mul_nonneg (by positivity) (a _ (Finset.mem_range.mp v)).le) (c _).le
    refine ⟨C (k+1)+∑ i ∈ range k, L i,add_pos_of_pos_of_nonneg (c _) (sum_nonneg l),?_⟩
    intro J f x H R e g
    have d : ContDiff ℝ (k+1) f := g.smooth.of_le (by exact_mod_cast e)
    have u := g.nonneg
    have v := g.value
    have r := g.pos x
    have y := eq_sub_of_add_eq' (differentiated_balance g.pos d x).symm
    rw [←abs_of_pos r,←abs_mul,y,add_mul,add_mul]
    apply (abs_sub ..).trans
    apply add_le_add (g.high _ e)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [sum_mul,sum_mul]
    apply sum_le_sum
    intro i hi
    have z := Finset.mem_range.mp hi
    have j := b i z (by omega : i+1≤J) g
    have h := g.rel (k-i) (by omega) (by omega)
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      _ ≤ (k.choose i:ℝ) * |iteratedDeriv (i+1) (logOf f) x| *
          (C (k-i) * H^(k-i)*f x) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = ((k.choose i:ℝ) * C (k-i) * H^(k-i)) *
          (|iteratedDeriv (i+1) (logOf f) x| * f x) := by ring
      _ ≤ ((k.choose i:ℝ) * C (k-i) * H^(k-i)) * (A i * H^i * R) :=
        mul_le_mul_of_nonneg_left j (by have w := c (k-i); positivity)
      _ = L i * H^k * R := by
        unfold L
        rw [show H^k = H^(k-i)*H^i by rw [←pow_add,Nat.sub_add_cancel z.le]]
        ring

end

/-! ## Control of every logarithmic derivative by a single reflected variation density -/

section
open Finset
variable {i j m : ℕ} {q t r D e : ℝ}
open TimeFourier
namespace Band
variable (B : Band) {J k : ℕ}

def variation (e D t : ℝ) := B.speed D (-|t|) / B.d e D (-|t|)

theorem d_pos (p : 0≤D) (u : 0<e) (t : ℝ) : 0 < B.d e D t :=
  u.trans_le (B.d_lower p _ _)

theorem thick_pos (p : 0≤D) (u : 0<e) (J : ℕ) (t : ℝ) : 0 < B.thick J e D t :=
  u.trans_le (B.thick_range p _ _ _).1

theorem variation_bound (p : 0≤D) (u : 0<e) (t : ℝ) :
    0 ≤ B.variation e D t ∧ B.variation e D t ≤ B.cap := by
  have h := B.d_pos p u (-|t|)
  refine ⟨div_nonneg (B.speed_nonneg p _) h.le,(div_le_iff₀ h).mpr ?_⟩
  exact (B.speed_bound p e _).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ u.le) B.cap_pos.le)

theorem scale_at (p : 0≤D) (u : 0<e) (J : ℕ) (t : ℝ) :
    AtScale (cost J) J (B.thick J e D) t B.cap (B.speed D (-|t|)) := by
  refine ⟨B.thick_pos p u J,B.thick_smooth J _ _,B.cap_pos.le,B.speed_nonneg p _,?_,?_⟩
  · intro i h
    rw [B.thick_jet h]
    exact B.thick_control p _ _ _ _
  · rintro (_|i) a h
    · omega
    rw [B.thick_jet h]
    exact B.thick_relative p u.le _ _ _

end Band

variable {k J : ℕ}

theorem logarithmic_pointwise (w : k+1≤J) :
    ∃ A : ℝ, 0<A ∧ ∀ B : Band, ∀ {e D : ℝ}, 0≤D → 0<e → ∀ t,
      |iteratedDeriv (k+1) (logOf (B.thick J e D)) t| ≤ A * B.cap^k * B.variation e D t ∧
      A * B.cap^k * B.variation e D t ≤ A * B.cap^(k+1) := by
  obtain ⟨A,a,b⟩ := log_bound (cost J) (fun _ => zero_lt_one.trans_le (cost_ge _ _)) k
  refine ⟨A,a,fun B e D p u t => ?_⟩
  have i := B.cap_pos
  constructor
  · rw [Band.variation,←mul_div_assoc,le_div_iff₀ (B.d_pos p u _)]
    exact (mul_le_mul_of_nonneg_left (B.thick_bounds p J e t).1 (abs_nonneg _)).trans
      (b w (B.scale_at p u J t))
  · rw [pow_succ,←mul_assoc]
    exact mul_le_mul_of_nonneg_left (B.variation_bound p u _).2 (by positivity)

end

/-! ## The exact integral of the common logarithmic variation density -/

section
open Finset
variable {i j m : ℕ} {q t r D e : ℝ}
variable {f : ℝ → ℝ} {x H : ℝ} {J k : ℕ}

theorem mirrored_integral (i : IntegrableOn f (Iic 0)) :
    Integrable (fun x => f (-|x|)) ∧
      (∫ x : ℝ, f (-|x|)) = 2 * ∫ x in Iic 0, f x := by
  have j : IntegrableOn (fun x => f (-x)) (Ici 0) :=
    IntegrableOn.comp_neg_Ici (by simpa)
  have l : EqOn (fun x => f (-|x|)) f (Iic 0) := by
    intro x h
    dsimp only
    rw [abs_of_nonpos (show x≤0 from h),neg_neg]
  have r : EqOn (fun x => f (-|x|)) (fun x => f (-x)) (Ioi 0) := by
    intro x h
    dsimp only
    rw [abs_of_pos (show 0<x from h)]
  have u : Integrable (fun x => f (-|x|)) := by
    rw [←integrableOn_univ,←Iic_union_Ioi (a:=(0:ℝ)),integrableOn_union]
    exact ⟨i.congr_fun l.symm measurableSet_Iic,
      (j.mono_set Ioi_subset_Ici_self).congr_fun r.symm measurableSet_Ioi⟩
  refine ⟨u,?_⟩
  rw [←integral_add_compl (measurableSet_Iic (a:=(0:ℝ))) u,compl_Iic,
    setIntegral_congr_fun measurableSet_Iic l,setIntegral_congr_fun measurableSet_Ioi r,
    integral_comp_neg_Ioi,neg_zero,two_mul]

namespace Band
variable (B : Band)

theorem speed_integrable (D : ℝ) : IntegrableOn (B.speed D) (Iic 0) := by
  unfold speed IntegrableOn
  apply integrable_finsetSum
    (f:=fun i t => B.mass D i * (rate i * exp (rate i*t)))
  intro i _
  apply Integrable.const_mul
  rcases (rate_nonneg i).eq_or_lt with a|a
  · simp [←a]
  exact (integrableOn_exp_mul_Iic a 0).const_mul _

theorem d_cont (e D : ℝ) : Continuous (B.d e D) :=
  continuous_iff_continuousAt.mpr fun t => (B.d_deriv e D t).continuousAt

theorem speed_cont (D : ℝ) : Continuous (B.speed D) := by
  unfold speed
  exact continuous_finsetSum _ fun _ _ => by fun_prop

theorem total_variation (p : 0≤D) (u : 0<e) :
    Integrable (B.variation e D) ∧
    (∫ t, B.variation e D t) = 2 * log ((e+D) / B.limit e D) := by
  let a := fun t => B.speed D t / B.d e D t
  have h := B.d_pos p u
  have v := u.trans_le (B.limit_small p e).1
  have c : Continuous a := (B.speed_cont D).div (B.d_cont e D) (fun x => (h x).ne')
  have g : IntegrableOn a (Iic 0) := by
    apply ((B.speed_integrable D).div_const e).mono' c.aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (B.speed_nonneg p _) (h x).le)]
    exact div_le_div_of_nonneg_left (B.speed_nonneg p _) u (B.d_lower p _ _)
  have b : ∀ t, HasDerivAt (logOf (B.d e D)) (a t) t :=
    fun t => (B.d_deriv e D t).log (h t).ne'
  have z := integral_Iic_of_hasDerivAt_of_tendsto
    (b 0).continuousAt.continuousWithinAt (fun t _ => b t) g ((B.d_limit p e).log v.ne')
  obtain ⟨i,m⟩ := mirrored_integral g
  refine ⟨i,m.trans ?_⟩
  rw [z,logOf,B.tip,log_div (by positivity) v.ne']

end Band

end

/-! ## Uniform supremum and integral estimates for all required logarithmic derivatives -/

section
open Finset
variable {i j m : ℕ} {q t r D e : ℝ}
variable {f : ℝ → ℝ} {x H : ℝ} {J k : ℕ}

theorem logarithmic_bounds (w : k+1≤J) :
    ∃ A : ℝ, 0<A ∧ ∀ B : Band, ∀ {e D : ℝ}, 0≤D → 0<e →
      let g := iteratedDeriv (k+1) (logOf (B.thick J e D))
      Continuous g ∧ Integrable g ∧
      (∀ t, |g t| ≤ A * B.cap^(k+1)) ∧
      (∫ t, |g t|) ≤ 2*A*B.cap^k * log ((e+D) / B.limit e D) := by
  obtain ⟨A,a,b⟩ := logarithmic_pointwise w
  refine ⟨A,a,fun B e D p u => ?_⟩
  intro g
  have s : ContDiff ℝ J (logOf (B.thick J e D)) :=
    (B.thick_smooth J _ _).log fun y => (B.thick_pos p u J y).ne'
  have c : Continuous g := s.continuous_iteratedDeriv _ (by exact_mod_cast w)
  obtain ⟨i,r⟩ := B.total_variation p u
  have j := i.const_mul (A * B.cap^k)
  have h (t : ℝ) : |g t| ≤ A * B.cap^k * B.variation e D t := (b B p u t).1
  have k₀ : Integrable g := j.mono' c.aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact h t)
  refine ⟨c,k₀,fun t => (h t).trans (b B p u _).2,?_⟩
  apply (integral_mono k₀.abs j h).trans_eq
  rw [integral_const_mul,r]
  ring

end

end SlowHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.SlowHeat.differentiated_balance
#print axioms MigrationGeometry.Carrier.SlowHeat.log_bound
#print axioms MigrationGeometry.Carrier.SlowHeat.logarithmic_pointwise
#print axioms MigrationGeometry.Carrier.SlowHeat.Band.total_variation
#print axioms MigrationGeometry.Carrier.SlowHeat.logarithmic_bounds
