import SolitonClassification.Reflection.ShootingGraph

/-! # Arbitrary convergent targets matching the averaged endpoint -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Shooting
open Family.Pointwise
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set (Z × ℝ)} {F : Z × ℝ → Data ℝ} {a : Z} {b : ℝ}

variable [CompleteSpace Z]

theorem shift_targets (i : IsOpen U) (s : ContDiffOn ℝ ∞ F U) (h : (a,b)∈U)
    (d : slope F a b ⊤≠0) {T : Data ℝ} (m : F (a,b) ⊤=T ⊤) {r : ℝ} (j : 0<r) :
    ∃ (N : ℕ) (g : Base Z → Data ℝ),
      ∀ᶠ u in 𝓝 (a,T), ContDiffAt ℝ ∞ g u ∧
        ∀ n : Index, (N:Index)≤n → (u.1,g u n)∈U ∧ g u n∈Metric.ball b r ∧
          F (u.1,g u n) n=u.2 n := by
  obtain ⟨N,ρ,G,e,f⟩ := targets i s h d r j
  let D := (F (a,b)).comp ρ-T
  let w (k : ℕ) : Data ℝ := sectionAt 0 (early k (share D))
  have u : Tendsto w atTop (𝓝 D) := by
    have v : ∀ t, share D (⊤,t)=0 := by
      intro t
      change F (a,b) (ρ ⊤)-T ⊤=0
      rw [e ⊤ le_top,m,sub_self]
    exact ((sectionAt (E:=ℝ) 0).continuous.tendsto _).comp (early_limit v)
  have z := tendsto_const_nhds (x:=a) |>.prodMk_nhds (u.const_add T)
  rw [show T+D=(F (a,b)).comp ρ from add_sub_cancel _ _] at z
  obtain ⟨M,l⟩ := (z.eventually f.eventually_nhds).exists
  let J (p : Base Z) := (p.1,p.2+w M)
  have c : ContDiff ℝ ∞ J := contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  refine ⟨max M N,G ∘ J,?_⟩
  filter_upwards [(c.continuous.tendsto (a,T)).eventually l] with p t
  refine ⟨t.1.comp p c.contDiffAt,fun n k => ⟨(t.2 n).1,(t.2 n).2.1,?_⟩⟩
  have l₁ : (M:Index)≤n := le_trans (by exact_mod_cast le_max_left M N) k
  have l₂ : (N:Index)≤n := le_trans (by exact_mod_cast le_max_right M N) k
  have b1 := (t.2 n).2.2
  change F (p.1,G (J p) n) (ρ n)=p.2 n+early M (share D) (n,0) at b1
  rw [e n l₂,early_zero _ _ _ l₁,add_zero] at b1
  exact b1

end Shooting

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Shooting.shift_targets
