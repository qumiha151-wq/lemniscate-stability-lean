import LengthGrowth.ActualFlow.BellInput
import LengthGrowth.ActualFlow.BellVars

/-! The actual fields in the reference coordinate satisfy the pair
bounds for the polynomial and the two primitive remainders. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join.ReadFamily
set_option maxHeartbeats 800000

variable {a : Profile} {L b c H P R D η K M N J ρ F T : ℝ}

def bvar (S : ReadFamily a R D η K M N J ρ F T) (g : Forcing) (t : ℝ) : BellVars :=
  let m := stretch (lengthAt R a.w t) (S.offset g t)
  ⟨fun _ => m, fun x => a.k (m*x), fun x => deriv a.k (m*x),
    fun x => deriv (deriv a.k) (m*x), S.pen g t 0, S.pen g t 1, S.pen g t 2⟩

private theorem column_size (ha : Matching.Front a) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ i : ℕ, i ≤ 3 → ∀ s : ℝ, 0 ≤ s →
      |iteratedDeriv i a.k s| ≤ C := by
  obtain ⟨A,hA,hk⟩ := front_jet_five ha
  refine ⟨2+A,by linarith,?_⟩
  intro i hi s hs
  have h := (hk i (by omega) s hs).trans
    (mul_le_of_le_one_right hA.le (Real.exp_le_one_iff.mpr (by linarith)))
  rcases i with _|i
  · rw [iteratedDeriv_zero] at h ⊢
    rw [abs_le] at h ⊢
    constructor <;> linarith
  rw [iteratedDeriv_succ',deriv_sub_const_fun,← iteratedDeriv_succ'] at h
  exact h.trans (le_add_of_nonneg_left (by norm_num))

private theorem column_pair (ha : Matching.Front a) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ {L b c H P : ℝ}, 1 ≤ L → |b| ≤ 1/2 → |c| ≤ 1/2 →
      1 ≤ P → 0 ≤ H → |b-c| ≤ P*H → ∀ i : ℕ, i ≤ 2 →
      PairSup L H (C*P) (fun x => iteratedDeriv i a.k (stretch L b*x))
        (fun x => iteratedDeriv i a.k (stretch L c*x)) := by
  obtain ⟨C,hC,hk⟩ := column_size ha
  refine ⟨C,hC,?_⟩
  intro L b c H P hL hb hc hP hH hd i hi
  have hp : 0 < C := by linarith
  have hi' := (contDiff_infty.mp a.smooth.1 (i+1)).differentiable_iteratedDeriv i
    (by exact_mod_cast Nat.lt_succ_self i)
  have col {z : ℝ} (hz : |z| ≤ 1/2) :
      PointCap L (C*P) (fun x => iteratedDeriv i a.k (stretch L z*x)) :=
    ⟨by positivity,hi'.continuous.comp (continuous_const.mul continuous_id),
      fun x hx => (hk i (by omega) _ (mul_nonneg (stretch_pos hL hz).le hx.1)).trans
        (le_mul_of_one_le_right hp.le hP)⟩
  refine ⟨col hb,col hc,by positivity,(col hb).cont.sub (col hc).cont,fun x hx => ?_⟩
  have h := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => hi' y)
    (fun y hy => by rw [Real.norm_eq_abs, ← iteratedDeriv_succ]; exact hk _ (by omega) y hy)
    (show stretch L c*x ∈ Ici 0 from mul_nonneg (stretch_pos hL hc).le hx.1)
    (show stretch L b*x ∈ Ici 0 from mul_nonneg (stretch_pos hL hb).le hx.1)
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
  exact h.trans ((mul_le_mul_of_nonneg_left ((stretch_shift_diff hL hx b c).trans hd)
    hp.le).trans_eq (mul_assoc _ _ _).symm)

private theorem column_scale {C : ℝ} (hC : 2 ≤ C)
    (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (hc : |c| ≤ 1/2)
    (hP : 1 ≤ P) (hH : 0 ≤ H) (hd : |b-c| ≤ P*H) :
    PairSup L H (C*P) (fun _ => stretch L b) (fun _ => stretch L c) := by
  have h₁ : 1 ≤ C := by linarith
  have h₂ := hC.trans (le_mul_of_one_le_right (zero_le_one.trans h₁) hP)
  have bound {z : ℝ} (hz : |z| ≤ 1/2) :
      PointCap L (C*P) (fun _ => stretch L z) := by
    refine ⟨by positivity,continuous_const,fun _ _ => ?_⟩
    rw [abs_of_pos (stretch_pos hL hz)]
    linarith [stretch_le hL hz]
  refine ⟨bound hb,bound hc,by positivity,continuous_const.sub continuous_const,fun _ _ => ?_⟩
  rw [Pi.sub_apply,stretch_diff hL,mul_assoc]
  exact (div_le_self (abs_nonneg _) hL).trans (hd.trans (le_mul_of_one_le_left
    (by positivity) h₁))

theorem bvar_ball (ha : Matching.Front a) (hw : 0 < a.w) (hD : 0 < D) (hη : 0 < η)
    (hη' : η ≤ a.w/256) (K M N J ρ F T : ℝ) :
    ∃ A B : ℝ, 1 ≤ A ∧ 0 < B ∧ ∀ᶠ R : ℝ in atTop,
      ∀ S : ReadFamily a R D η K M N J ρ F T,
      ∀ g j : Forcing, ‖g‖ ≤ 1/R → ‖j‖ ≤ 1/R → ∀ᵐ t ∂half,
        BellControl (lengthAt R a.w t) (R*‖g-j‖) A (B/R*Real.exp (-η*t))
          (S.bvar g t) (S.bvar j t) := by
  obtain ⟨B,hB,hb⟩ := pen_ball ha hw hD hη hη' K M N J ρ F T
  obtain ⟨C,hC,hc⟩ := column_pair ha
  let P := 1+|sensitivity D a.w η K M N J|
  have hP : 1 ≤ P := le_add_of_nonneg_right (abs_nonneg _)
  have hA : 1 ≤ C*P := one_le_mul_of_one_le_of_one_le (by linarith) hP
  refine ⟨C*P,B,hA,hB,?_⟩
  filter_upwards [hb,small_ball ha hw hD η K M N J ρ F T hη,eventually_ge_atTop B]
    with R hp hs hBR S g j hg hj
  have hR := hB.trans_le hBR
  have ball {f : Forcing} (hf : ‖f‖ ≤ 1/R) : readBall a R D η K M N J ρ f :=
    (mul_le_mul_of_nonneg_left hf (Real.sqrt_nonneg _)).trans (hs S).1
  filter_upwards [hp S g j hg hj,half_pos] with t hu ht
  have hl := S.domain.long.trans (length_min hw.le R t)
  have hH : 0 ≤ R*‖g-j‖ := by positivity
  have hY : B/R*Real.exp (-η*t) ≤ 1 :=
    (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hη.le) ht.le))).trans ((div_le_one hR).mpr hBR)
  have hg' := (S.law (ball hg)).small t
  have hj' := (S.law (ball hj)).small t
  have hd := S.pen_offset (ball hg) (ball hj) t
  have hm := column_scale hC hl hg' hj' hP hH hd
  have hk := hc hl hg' hj' hP hH hd
  obtain ⟨hw,hv,hw₂,hv₂,hz⟩ := hu
  refine ⟨hl,hH,hA,by positivity,hY,hm,?_,?_,?_,hw,hv,hw₂,hv₂,hz⟩
  · simpa only [bvar,iteratedDeriv_zero] using hk 0 (by decide)
  · simpa only [bvar,iteratedDeriv_one] using hk 1 (by decide)
  · simpa only [bvar,show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero]
      using hk 2 (by decide)

end LengthGrowth.RotatingFront.Rows.Join.ReadFamily

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.bvar_ball
