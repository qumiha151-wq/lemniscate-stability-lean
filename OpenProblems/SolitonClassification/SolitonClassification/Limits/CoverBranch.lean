import SolitonClassification.Limits.ParameterDomain

/-! # A single signed family covers the entire corresponding high-stress end -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace Family
variable {q : ℝ} (f : Family q)

theorem covers :
    ∃ R, ∀ p : Profile, R≤p.H → p.TwoRoots → 0≤p.across 0*q → f.Models p := by
  apply by_large_sequence
  intro p h b
  push Not at b
  obtain ⟨φ,_,Y,W,a⟩ := Profile.compact h
  have j (n : ℕ) : (p (φ n)).TwoRoots := (b _).1
  obtain ⟨q',u,m⟩ := a.near_circle j
  have e : q'=q := by
    have c : Continuous Phased.Y := by unfold Phased.Y;fun_prop
    have z := (c.tendsto _).comp (m.sample tendsto_id (fun _ => 0))
    have v : 0≤q'*q := ge_of_tendsto (z.mul_const q)
      (Eventually.of_forall fun n => (b (φ n)).2.1)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (u.trans f.root.symm) with w|w
    · exact w
    rw [w] at v
    nlinarith [γ_pos,f.root]
  subst q'
  obtain ⟨R,l⟩ := short_is_pure
  obtain ⟨ψ,i,k⟩ := extraction_of_frequently_atTop
    ((a.two_charts j).and (a.high.eventually (eventually_ge_atTop R))).frequently
  let g (n : ℕ) := Classical.choice (k n).1
  have g₁ (n : ℕ) : (p (φ (ψ n))).a=1 := Profile.pure_unit (l _ (k n).2 (j _)).1
  have v := a.rate_infinite.comp i.tendsto_atTop
  have C := m.comp i
  have w := (parameter_limits g v C).2
  obtain ⟨θ,d,o⟩ := extraction_of_frequently_atTop (w.eventually f.domain).frequently
  have A (n : ℕ) : f.Domain (parameter (g (θ n))) := o n (par_pos _)
  have E := f.match_limit (fun n => g (θ n)) (v.comp d.tendsto_atTop)
    (C.comp d) (fun n => g₁ _) (fun n => j _) (fun n => (A n).1)
  obtain ⟨n,t⟩ := E.exists
  exact (b (φ (ψ (θ n)))).2.2 ⟨g _,_,A n,rfl,t⟩

end Family

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.Family.covers
