import LengthGrowth.ActualFlow.ShortTransport
import LengthGrowth.ActualFlow.ShortEuclidean

noncomputable section
open Real Set
namespace LengthGrowth.RotatingFront.Short
open Tail Matching RealPlanes

variable {α : ℝ} (H : Root seedW α)

/-- Scalar comparison of every transported observation, with a strict
initial gap independent of the observation time. -/
private theorem at_contact {Y : ℝ → State} {a b μ r : ℝ} {e : ℝ → V4}
    (p : Contact (late H) e a b μ r)
    (rows : ∀ s ∈ Ioo a b, LateRows (Y s) μ)
    (he : ContinuousOn e (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ v : V4, HasDerivAt e v t ∧ ‖v-lin (Y t) (e t)‖ ≤ r)
    (u : ℝ) (hu : 0 ≤ u) :
    ‖observe H u (e p.T)‖ ≤ exp (α*(p.T-a)) * (late H).rho (e a) +
      (p.B p.T - exp (α*(p.T-a)) * p.B a) := by
  let F (s : ℝ) := exp (α*(p.T-s)) * p.B s
  have cf : Continuous F :=
    (Real.continuous_exp.comp (by fun_prop : Continuous (fun s => α*(p.T-s)))).mul p.cont
  have ct := transport_cont H u (he.mono (Icc_subset_Icc_right p.time.2))
  have diff : ‖transport H p.T u e p.T‖ ≤
      ‖transport H p.T u e a‖ + (F p.T - F a) := by
    apply sub_growth p.time.1.le ct cf.continuousOn
    intro t ht
    have st : t ∈ Ioo a b := ⟨ht.1,ht.2.trans_le p.time.2⟩
    obtain ⟨v,der,hv⟩ := hd t st
    obtain ⟨w,dw,bw⟩ := p.slope t ht
    have df : HasDerivAt F (exp (α*(p.T-t)) * (w-α*p.B t)) t := by
      apply (((((hasDerivAt_id' t).const_sub p.T).const_mul α).exp).mul dw).congr_deriv
      ring
    have bound := ((late H).lower (e t)).trans (p.major t ⟨ht.1.le,ht.2.le⟩)
    have h := late_forcing H (rows t st) hv bound
    refine ⟨_,_,transport_deriv H der p.T u,df,?_⟩
    apply (transport_norm H ht.2.le hu _).trans
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    change μ*p.B t + 6*r ≤ w at bw
    linarith only [h,bw]
  rw [transport_end] at diff
  rw [show F p.T = p.B p.T by simp [F]] at diff
  exact diff.trans (add_le_add_left (transport_start H p.time.1.le hu e) _)

/-- Late-time linear estimate, including an arbitrary bounded derivative
defect. The proof never differentiates the supremum defining the norm. -/
theorem late_bound {Y : ℝ → State} {a b μ : ℝ} (hμ : 0 ≤ μ)
    (rows : ∀ s ∈ Ioo a b, LateRows (Y s) μ) : LinearBound (late H) Y a b μ := by
  intro e r hab hr he hd
  by_contra! bad
  obtain ⟨p⟩ := contact_of_failure hab hμ hr he bad
  have h : (late H).rho (e p.T) ≤ exp (α*(p.T-a)) * (late H).rho (e a) +
      (p.B p.T - exp (α*(p.T-a)) * p.B a) :=
    envelope_le H _ (at_contact H p rows he hd)
  rw [p.finish] at h
  linarith only [h,mul_lt_mul_of_pos_left p.start (exp_pos (α*(p.T-a)))]

end LengthGrowth.RotatingFront.Short
#print axioms LengthGrowth.RotatingFront.Short.late_bound
