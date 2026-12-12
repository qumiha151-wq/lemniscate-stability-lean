import LengthGrowth.ActualFlow.PhaseSplit
import Mathlib.Topology.MetricSpace.Contracting

/-!
Banach-space arguments in Sections 4–7 of LogarithmicClosedFlow.md.
The moving-domain PDE estimates, the profile and reconstruction are inputs
to the application. This module works with arbitrary normed spaces and the
sup norm on products. An equivalent sum norm only changes the constants.
-/

noncomputable section
open Set Metric Filter Topology
open scoped NNReal
namespace LengthGrowth.RotatingFront

variable {X Y Z W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Invert the composite of the linearized equation and the patched
operator when the cutoff error is at most one half. -/
theorem patched_right_inverse [CompleteSpace Y]
    (L : X →L[ℝ] Y) (P : Y →L[ℝ] X)
    (defect : ‖ContinuousLinearMap.id ℝ Y - L.comp P‖ ≤ 1/2) :
    ∃ R : Y →L[ℝ] X, (∀ f, L (R f) = f) ∧ ‖R‖ ≤ 2 * ‖P‖ := by
  let A := L.comp P
  let D := ContinuousLinearMap.id ℝ Y - A
  have small (x : Y) : ‖D x‖ ≤ 1/2 * ‖x‖ :=
    (D.le_opNorm x).trans (mul_le_mul_of_nonneg_right defect (norm_nonneg x))
  have lower (x : Y) : ‖x‖ ≤ 2 * ‖A x‖ := by
    have h : ‖x - A x‖ ≤ 1/2 * ‖x‖ := small x
    linarith [norm_sub_norm_le x (A x)]
  have inj : Function.Injective A := by
    intro x y he
    have h := lower (x-y)
    rw [map_sub, he, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  have solve (f : Y) : ∃ x, A x = f := by
    let F := fun x => D x + f
    let q : ℝ≥0 := ⟨1/2, by norm_num⟩
    have h : ContractingWith q F := by
      refine ⟨show (1:ℝ)/2 < 1 by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
      intro x y
      simp only [F, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub]
      exact small (x-y)
    obtain ⟨x,hx,_⟩ := h.exists_fixedPoint 0 (edist_ne_top _ _)
    have hfix : x - A x + f = x := hx
    exact ⟨x, by
      have eq : x + (f - A x) = x + (0:Y) := by
        calc
          _ = x - A x + f := by abel
          _ = _ := by rw [hfix, add_zero]
      exact (sub_eq_zero.mp (add_left_cancel eq)).symm⟩
  choose B hB using solve
  let G : Y →ₗ[ℝ] Y := {
    toFun := B
    map_add' := fun x y => inj (by rw [hB, map_add, hB, hB])
    map_smul' := fun a x => inj (by simp [hB]) }
  have bound (f : Y) : ‖G f‖ ≤ 2 * ‖f‖ := by
    change ‖B f‖ ≤ _
    simpa only [hB] using lower (B f)
  let J := G.mkContinuous 2 bound
  refine ⟨P.comp J, hB, ?_⟩
  have hJ : ‖J‖ ≤ 2 := J.opNorm_le_bound (by norm_num) bound
  apply (P.opNorm_comp_le J).trans
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left hJ (norm_nonneg _)

/-- Correct the localized terminal mode by one application of the
right inverse. The loss in the closing scalar is controlled separately. -/
theorem correct_mode (L : X →L[ℝ] Y) (R : Y →L[ℝ] X)
    (α : X →L[ℝ] ℝ) (v : X) (right : ∀ f, L (R f) = f)
    (signal : 3/4 ≤ |α v|) (loss : ‖α‖ * (‖R‖ * ‖L v‖) ≤ 1/4) :
    L (v - R (L v)) = 0 ∧ 1/2 ≤ |α (v - R (L v))| ∧
      ‖v - R (L v)‖ ≤ ‖v‖ + ‖R‖ * ‖L v‖ := by
  refine ⟨by rw [map_sub, right, sub_self], ?_,
    (norm_sub_le _ _).trans (add_le_add le_rfl (R.le_opNorm _))⟩
  have e := (α.le_opNorm (R (L v))).trans
    ((mul_le_mul_of_nonneg_left (R.le_opNorm _) (norm_nonneg _)).trans loss)
  rw [map_sub, ← Real.norm_eq_abs]
  rw [← Real.norm_eq_abs] at signal
  exact le_trans (by linarith only [signal,e]) (norm_sub_norm_le _ _)

/-- Equation (14), including the operator norm of the new right inverse. -/
theorem close_scalar (L : X →L[ℝ] Y) (R : Y →L[ℝ] X)
    (α : X →L[ℝ] ℝ) (v : X) (right : ∀ f, L (R f) = f)
    (hom : L v = 0) (signal : 1/2 ≤ |α v|) :
    ∃ S : (Y × ℝ) →L[ℝ] X,
      (∀ p, L (S p) = p.1 ∧ α (S p) = p.2) ∧
      ‖S‖ ≤ ‖R‖ + 2 * (1 + ‖α‖ * ‖R‖) * ‖v‖ := by
  let B := R.comp (ContinuousLinearMap.fst ℝ Y ℝ)
  let h := ContinuousLinearMap.snd ℝ Y ℝ - α.comp B
  let S := B + ((α v)⁻¹ • h).smulRight v
  have formula (p : Y × ℝ) : S p = R p.1 + ((α v)⁻¹ * (p.2 - α (R p.1))) • v := rfl
  have nz : α v ≠ 0 := abs_pos.mp (by linarith)
  refine ⟨S, ?_, S.opNorm_le_bound (by positivity) ?_⟩
  · intro p
    rw [formula, map_add, map_smul, hom, smul_zero, add_zero, right,
        map_add, map_smul, smul_eq_mul]
    constructor
    · rfl
    · field_simp
      ring
  intro p
  have hR : ‖R p.1‖ ≤ ‖R‖ * ‖p‖ :=
    (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg _))
  have hc : ‖p.2 - α (R p.1)‖ ≤ (1 + ‖α‖ * ‖R‖) * ‖p‖ := by
    rw [add_mul, one_mul, mul_assoc]
    exact (norm_sub_le _ _).trans (add_le_add (norm_snd_le p)
      ((α.le_opNorm _).trans (mul_le_mul_of_nonneg_left hR (norm_nonneg _))))
  have hi : ‖(α v)⁻¹‖ ≤ 2 := by
    rw [norm_inv, Real.norm_eq_abs, inv_le_iff_one_le_mul₀ (abs_pos.mpr nz)]
    linarith
  rw [formula]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_mul, add_mul]
  apply add_le_add hR
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hi hc (norm_nonneg _) (by norm_num))
    (norm_nonneg v)).trans_eq (by ring)

/-- Solve all three linear equations in (16). The length path starts
at zero through the chosen primitive J, a right inverse of differentiation. -/
theorem triangular_right_inverse
    (L : X →L[ℝ] Y) (α : X →L[ℝ] ℝ) (Γ : X →L[ℝ] W)
    (D : Z →L[ℝ] W) (J : W →L[ℝ] Z) (primitive : ∀ w, D (J w) = w)
    (S : (Y × ℝ) →L[ℝ] X) (right : ∀ p, L (S p) = p.1 ∧ α (S p) = p.2) :
    ∃ T : ((Y × ℝ) × W) →L[ℝ] (X × Z),
      (∀ p, L (T p).1 = p.1.1 ∧ α (T p).1 = p.1.2 ∧ D (T p).2 - Γ (T p).1 = p.2) ∧
      ‖T‖ ≤ max ‖S‖ (‖J‖ * (1 + ‖Γ‖ * ‖S‖)) := by
  let B := S.comp (ContinuousLinearMap.fst ℝ (Y × ℝ) W)
  let C := J.comp (ContinuousLinearMap.snd ℝ (Y × ℝ) W + Γ.comp B)
  let T := B.prod C
  refine ⟨T, ?_, T.opNorm_le_bound ((norm_nonneg _).trans (le_max_left _ _)) ?_⟩
  · intro p
    refine ⟨(right p.1).1, (right p.1).2, ?_⟩
    change D (J (p.2 + Γ (S p.1))) - Γ (S p.1) = p.2
    rw [primitive, add_sub_cancel_right]
  intro p
  have hS : ‖S p.1‖ ≤ ‖S‖ * ‖p‖ :=
    (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg _))
  rw [max_mul_of_nonneg _ _ (norm_nonneg p)]
  apply norm_prod_le_iff.mpr
  refine ⟨hS.trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
  change ‖J (p.2 + Γ (S p.1))‖ ≤ _
  rw [mul_assoc]
  apply (J.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [add_mul, one_mul, mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add (norm_snd_le p)
    ((Γ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hS (norm_nonneg _))))

/-- Solve the equation on the closed ball. Only the chosen right inverse
is used, so this does not assert uniqueness for the original equation. -/
theorem nonlinear_ball [CompleteSpace X]
    (A : X → Y) (T : Y →L[ℝ] X) (right : ∀ f, A (T f) = f)
    (N : X → Y) (N0 : N 0 = 0) (f : Y)
    {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (center : ‖T‖ * ‖f‖ ≤ r/2)
    (small : 4 * ‖T‖ * C * r ≤ 1)
    (lip : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖N x - N y‖ ≤ C * (‖x‖ + ‖y‖) * ‖x-y‖) :
    ∃ x, ‖x‖ ≤ r ∧ A x = f + N x ∧ ‖x‖ ≤ 2 * ‖T‖ * ‖f‖ := by
  let F := fun x => T (f + N x)
  have c0 : ‖F 0‖ ≤ ‖T‖ * ‖f‖ := by simpa only [F, N0, add_zero] using T.le_opNorm f
  have contraction (x y : X) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
      ‖F x - F y‖ ≤ 1/2 * ‖x-y‖ := by
    simp only [F, ← map_sub, add_sub_add_left_eq_sub]
    apply (T.le_opNorm _).trans
    apply (mul_le_mul_of_nonneg_left (lip x y hx hy) (norm_nonneg T)).trans
    rw [← mul_assoc, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have := mul_le_mul_of_nonneg_left (add_le_add hx hy) (mul_nonneg (norm_nonneg T) hC)
    linarith only [this, small]
  have at0 (x : X) (hx : ‖x‖ ≤ r) : ‖F x‖ ≤ ‖T‖ * ‖f‖ + 1/2 * ‖x‖ := by
    have t := contraction x 0 hx (by simpa using hr)
    rw [sub_zero] at t
    linarith only [t, c0, norm_sub_norm_le (F x) (F 0)]
  let S := closedBall (0:X) r
  have norm_iff (x : X) : x ∈ S ↔ ‖x‖ ≤ r := by simp [S]
  have maps : MapsTo F S S := by
    intro x hx
    have h := (norm_iff x).mp hx
    exact (norm_iff _).mpr ((at0 x h).trans (by linarith only [h, center]))
  let q : ℝ≥0 := ⟨1/2, by norm_num⟩
  have hc : ContractingWith q (maps.restrict F S S) := by
    refine ⟨show (1:ℝ)/2 < 1 by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (F x) (F y) ≤ (1:ℝ)/2 * dist (x:X) (y:X)
    rw [dist_eq_norm, dist_eq_norm]
    exact contraction _ _ ((norm_iff _).mp x.property) ((norm_iff _).mp y.property)
  obtain ⟨x,hx,hfix,_⟩ := hc.exists_fixedPoint' isClosed_closedBall.isComplete maps
    (mem_closedBall_self hr) (edist_ne_top _ _)
  have h := (norm_iff x).mp hx
  refine ⟨x,h, (congrArg A hfix.eq.symm).trans (right _), ?_⟩
  have t := at0 x h
  rw [hfix.eq] at t
  linarith only [t]

/-- Constants after scalar closure and after the length equation.
Here the common bound on the original estimates is c. -/
def scalarCost (c : ℝ) : ℝ := 2*c + 2*(1 + 2*c^2)*(c + 2*c^2)

def systemCost (c : ℝ) : ℝ :=
  max c (max (scalarCost c) (c * (1 + c * scalarCost c)))

/-- These requirements on the reference length involve no function spaces. -/
structure LaunchRange (c σ l : ℝ) : Prop where
  length : 1 ≤ l
  mode : 8 * c^3 ≤ Real.sqrt l
  contraction : 4 * systemCost c ^ 2 * l ^ 3 * Real.exp (-(σ*l/2)) ≤ 1

/-- There is a single lower threshold on the length. The spaces and
operators can vary with that length. -/
theorem eventually_launch (c : ℝ) {σ : ℝ} (hs : 0 < σ) :
    ∀ᶠ l : ℝ in atTop, LaunchRange c σ l := by
  have hp : 0 < σ/2 := by positivity
  have htop : Tendsto (fun l : ℝ => (σ/2)*l) atTop atTop :=
    tendsto_id.const_mul_atTop hp
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp htop).const_mul
    (4 * systemCost c ^ 2 / (σ/2)^3)
  rw [mul_zero] at h
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ((8*c^3)^2),
    h.eventually (gt_mem_nhds zero_lt_one)] with l hl hb ht
  refine ⟨hl, ?_, ?_⟩
  · exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hb))
  change 4 * systemCost c ^ 2 / (σ/2)^3 * (((σ/2)*l)^3 * Real.exp (-((σ/2)*l))) < 1 at ht
  apply le_trans _ ht.le
  rw [show σ*l/2 = σ/2*l by ring]
  field_simp
  exact le_of_eq (by ring)

/-- The triangular linear solution with all operators constructed from the
patched inverse P and one terminal mode v. The constants below match
orders 1, sqrt(l), and l respectively in Sections 4, 5, and 6. -/
theorem linear_system [CompleteSpace Y]
    (A : X →L[ℝ] Y) (P : Y →L[ℝ] X) (v : X) (α : X →L[ℝ] ℝ)
    (Γ : X →L[ℝ] W) (D : Z →L[ℝ] W) (J : W →L[ℝ] Z)
    {c l : ℝ} (hc : 0 ≤ c) (hl : 1 ≤ l) (big : 8 * c^3 ≤ Real.sqrt l)
    (defect : ‖ContinuousLinearMap.id ℝ Y - A.comp P‖ ≤ 1/2)
    (signal : 3/4 ≤ |α v|) (primitive : ∀ w, D (J w) = w)
    (bp : ‖P‖ ≤ c) (bv : ‖v‖ ≤ c) (be : ‖A v‖ ≤ c/l)
    (ba : ‖α‖ ≤ c*Real.sqrt l) (bg : ‖Γ‖ ≤ c*Real.sqrt l) (bj : ‖J‖ ≤ c) :
    ∃ T : ((Y × ℝ) × W) →L[ℝ] (X × Z),
      (∀ p, A (T p).1 = p.1.1 ∧ α (T p).1 = p.1.2 ∧ D (T p).2 - Γ (T p).1 = p.2) ∧
      ‖T‖ ≤ systemCost c * l := by
  have pl : 0 < l := by linarith
  have ps : 0 < Real.sqrt l := Real.sqrt_pos.mpr pl
  have ss : 1 ≤ Real.sqrt l := by simpa using Real.sqrt_le_sqrt hl
  have sl : Real.sqrt l ≤ l := by nlinarith [Real.sq_sqrt pl.le]
  obtain ⟨R,hR,bR⟩ := patched_right_inverse A P defect
  have br : ‖R‖ ≤ 2*c := bR.trans (by gcongr)
  have lost : ‖α‖ * (‖R‖ * ‖A v‖) ≤ 1/4 := by
    calc
      _ ≤ c*Real.sqrt l * (2*c*(c/l)) := by gcongr
      _ = (8*c^3)/(4*Real.sqrt l) := by
        field_simp
        ring_nf
        rw [Real.sq_sqrt pl.le]
      _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨hom,sig,bc⟩ := correct_mode A R α v hR signal lost
  have bc' : ‖v - R (A v)‖ ≤ c + 2*c^2 := by
    apply bc.trans
    have be' := be.trans (div_le_self hc hl)
    rw [show 2*c^2 = 2*c*c by ring]
    gcongr
  obtain ⟨S,hS,bS⟩ := close_scalar A R α _ hR hom sig
  have bs : ‖S‖ ≤ scalarCost c * Real.sqrt l := by
    apply bS.trans
    calc
      _ ≤ 2*c + 2*(1 + (c*Real.sqrt l)*(2*c))*(c + 2*c^2) := by gcongr
      _ ≤ 2*c*Real.sqrt l + 2*(Real.sqrt l + (c*Real.sqrt l)*(2*c))*(c + 2*c^2) := by
        apply add_le_add (le_mul_of_one_le_right (by positivity) ss)
        gcongr
      _ = _ := by unfold scalarCost; ring
  have sc : 0 ≤ scalarCost c := by unfold scalarCost; positivity
  obtain ⟨T,hT,bT⟩ := triangular_right_inverse A α Γ D J primitive S hS
  refine ⟨T,hT,bT.trans (max_le ?_ ?_)⟩
  · apply bs.trans
    exact mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) sl ps.le
      (hc.trans (le_max_left _ _))
  calc
    _ ≤ c * (1 + c*Real.sqrt l*(scalarCost c*Real.sqrt l)) := by gcongr
    _ ≤ c * (l + c*Real.sqrt l*(scalarCost c*Real.sqrt l)) := by gcongr
    _ = c * (1 + c*scalarCost c) * l := by
      ring_nf
      rw [Real.sq_sqrt pl.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) pl.le

/-- The Section 7 existence result for (16), conditional on the initial
mode, the small patching defect and the displayed nonlinear estimates.
No right inverse of the full system is assumed. The data order groups
the equation and closure scalar first, then the length equation. -/
theorem solve_closed_system [CompleteSpace X] [CompleteSpace Z] [CompleteSpace Y]
    (A : X →L[ℝ] Y) (P : Y →L[ℝ] X) (v : X) (α : X →L[ℝ] ℝ)
    (Γ : X →L[ℝ] W) (D : Z →L[ℝ] W) (J : W →L[ℝ] Z)
    (f : (Y × ℝ) × W) (N : X × Z → (Y × ℝ) × W)
    {c σ l : ℝ} (hc : 0 ≤ c) (hs : 0 < σ) (range : LaunchRange c σ l)
    (defect : ‖ContinuousLinearMap.id ℝ Y - A.comp P‖ ≤ 1/2)
    (signal : 3/4 ≤ |α v|) (primitive : ∀ w, D (J w) = w)
    (bp : ‖P‖ ≤ c) (bv : ‖v‖ ≤ c) (be : ‖A v‖ ≤ c/l)
    (ba : ‖α‖ ≤ c*Real.sqrt l) (bg : ‖Γ‖ ≤ c*Real.sqrt l) (bj : ‖J‖ ≤ c)
    (res : ‖f‖ ≤ c * Real.exp (-(σ*l))) (N0 : N 0 = 0)
    (lip : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖N x - N y‖ ≤ c*l^2 * (‖x‖ + ‖y‖) * ‖x-y‖) :
    ∃ u a, ‖(u,a)‖ ≤ Real.exp (-(σ*l/2)) ∧
      A u = f.1.1 + (N (u,a)).1.1 ∧
      α u = f.1.2 + (N (u,a)).1.2 ∧
      D a - Γ u = f.2 + (N (u,a)).2 := by
  let r := Real.exp (-(σ*l/2))
  have hr : 0 < r := Real.exp_pos _
  have hl := range.length
  have pl : 0 < l := by linarith
  have size : r ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have e : Real.exp (-(σ*l)) = r*r := by
    unfold r
    rw [← Real.exp_add]
    congr 1
    ring
  obtain ⟨T,right,bt⟩ := linear_system A P v α Γ D J hc hl range.mode
    defect signal primitive bp bv be ba bg bj
  let k := systemCost c
  have ck : c ≤ k := le_max_left _ _
  have pk : 0 ≤ k := hc.trans ck
  have small : 4 * ‖T‖ * (c*l^2) * r ≤ 1 := by
    apply le_trans _ range.contraction
    calc
      _ ≤ 4*(k*l)*(k*l^2)*r := by gcongr
      _ = 4*systemCost c^2*l^3*r := by unfold k; ring
  have center : ‖T‖ * ‖f‖ ≤ r/2 := by
    rw [e] at res
    have u : c ≤ c*l^2 := le_mul_of_one_le_right hc (one_le_pow₀ hl)
    calc
      _ ≤ ‖T‖ * ((c*l^2)*(r*r)) := by gcongr; exact res.trans (by gcongr)
      _ = (4 * ‖T‖ * (c*l^2) * r) * (r/4) := by ring
      _ ≤ 1 * (r/4) := mul_le_mul_of_nonneg_right small (by positivity)
      _ ≤ r/2 := by linarith
  let B : X × Z → (Y × ℝ) × W := fun p => ((A p.1, α p.1), D p.2 - Γ p.1)
  have inv (p) : B (T p) = p := Prod.ext (Prod.ext (right p).1 (right p).2.1) (right p).2.2
  obtain ⟨⟨u,a⟩,h,eq,_⟩ := nonlinear_ball B T inv N N0 f hr.le (by positivity)
    center small (fun x y hx hy => lip x y (hx.trans size) (hy.trans size))
  exact ⟨u,a,h,congrArg (fun p => p.1.1) eq, congrArg (fun p => p.1.2) eq, congrArg Prod.snd eq⟩

end LengthGrowth.RotatingFront

#print axioms LengthGrowth.RotatingFront.eventually_launch
#print axioms LengthGrowth.RotatingFront.solve_closed_system
