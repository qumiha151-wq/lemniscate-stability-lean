import SolitonClassification.Limits.SmallTurning

/-! # Limiting length, inflection count and bending at fixed absolute turning number -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem fixed_turn {p : ℕ → Profile} {δ : ℝ} (d : 0<δ)
    (h : Tendsto (fun n => (p n).H) atTop atTop) (v : ∀ n x, δ≤(p n).slow.w x)
    (q : ℕ) (b : ∀ n, |(p n).rotation|=q*(2*π)) :
    ∃ (φ : ℕ → ℕ) (Y W : ℝ → ℂ) (L : ℝ), StrictMono φ ∧
      Convergence (fun n => (p (φ n)).slow) Y W ∧
      Tendsto (fun n => (p (φ n)).length) atTop (𝓝 L) ∧
      Ellipse Y W ∧ δ≤ratio Y^2 ∧ EllipseMoments Y W L q ∧
      ArcLimits (p ∘ φ) (fun _ => 0) (fun n => (p (φ n)).length)
        (2*q*(1+ratio Y^2)*kappaStar) ∧
      Tendsto (fun n => (p (φ n)).energy) atTop
        (𝓝 (γ*((q:ℝ)/omega0*ovalMoment (ratio Y) 3))) := by
  obtain ⟨φ,Y,W,L,i,a,l,e,f⟩ := turn_subsequence d h v (fun n => (b n).le)
  obtain ⟨r,m,c,g⟩ := a.ellipse_counts (norm_pos_iff.mp e.1) l
  obtain ⟨n,t⟩ := (a.circuits l e m).exists
  have j : (r:ℝ)=(q:ℝ) := mul_right_cancel₀
    (by positivity : (2*π:ℝ)≠0) (t.symm.trans (b (φ n)))
  have u : r=q := by exact_mod_cast j
  subst r
  exact ⟨φ,Y,W,L,i,a,l,e,f,m,c,g⟩

namespace Profile
variable (p : Profile)

def minimumStress := sInf (range p.slow.w)

theorem least_stress :
    ∃ t∈Ico 0 p.length, p.slow.w t=p.minimumStress ∧ ∀ x, p.minimumStress≤p.slow.w x := by
  have k := p.w_period p.lap
  obtain ⟨s,v⟩ := Pitch.peak p.slow.w_c.neg (fun x => congrArg Neg.neg (k x)) p.length_pos
  have e : IsLeast (range p.slow.w) (p.slow.w s) := by
    refine ⟨mem_range_self _,?_⟩
    rintro _ ⟨t,rfl⟩
    exact neg_le_neg_iff.mp (v t)
  obtain ⟨t,i,j⟩ := k.exists_mem_Ico p.length_pos s 0
  rw [zero_add] at i
  rw [minimumStress,e.csInf_eq]
  exact ⟨t,i,j.symm,fun x => e.2 (mem_range_self x)⟩

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.fixed_turn
#print axioms ClosedSimilarity.Limits.Profile.least_stress
