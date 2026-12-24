import SolitonClassification.Spiral.DepartureBridge
import SolitonClassification.Ray.FullReturn

/-! # Uniform convergence to the diameter and the return parabola -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {M C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)

theorem subsequence_test {α : Type*} [TopologicalSpace α] {f : ℕ → α} {p : α}
    (test : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      ∃ ψ : ℕ → ℕ, Tendsto (fun n => f (φ (ψ n))) atTop (𝓝 p)) :
    Tendsto f atTop (𝓝 p) := by
  by_contra h
  obtain ⟨S,s,u⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
  choose φ a b using frequently_atTop.mp u
  obtain ⟨ψ,k⟩ := test φ (tendsto_atTop_mono a tendsto_id)
  obtain ⟨n,d⟩ := (k.eventually_mem s).exists
  exact b (ψ n) d

namespace Far
variable (e : Far z B)
include e

theorem departure {Y W : ℝ → ℂ} (g : Convergence (fun n => (z n).motion) Y W) :
    Ray.Departure (fun n => (z n).motion) Y W := by
  have y : Y 0=1 := tendsto_nhds_unique (g.point 0) e.startY
  obtain ⟨C,k⟩ := Frame.budgets (M:=4) (by norm_num)
  obtain ⟨s,_,h⟩ := e.enter 4 C
  refine ⟨g,by rw [y,norm_one],tendsto_nhds_unique (g.value 0) e.startW,reach,reach_pos,?_⟩
  intro t ht
  have f : t ≤ (48*4)*‖W t‖ := by
    apply ge_of_tendsto ((g.value t).norm.const_mul (48*4))
    filter_upwards [h,(e.long ht.1).eventually (eventually_ge_atTop (2*s))] with n a b
    exact a.outer k le_rfl b ht.2
  linarith only [f,ht.1]

theorem return_pair (i : t ∈ Icc (0:ℝ) endTime)
    {y : ℕ → ℝ} (h : Tendsto y atTop (𝓝 t)) :
    Tendsto (fun n => ((z n).motion.Y (y n),(z n).motion.W (y n))) atTop
      (𝓝 ((↑(1-γ*t):ℂ),-(waveHeight t:ℂ))) := by
  refine subsequence_test ?_
  intro φ f
  obtain ⟨ψ,j,Y,W,g⟩ := (e.sub f).extract
  have v := (e.sub f).sub j.tendsto_atTop
  change Convergence (fun n => (((z ∘ φ) ∘ ψ) n).motion) Y W at g
  have a : Y 0=1 := tendsto_nhds_unique (g.point 0) v.startY
  obtain ⟨u,k⟩ := (v.departure g).profile i
  rw [a,mul_one] at u k
  have p : Tendsto (fun n => (n,y (φ (ψ n)))) atTop (focus t) :=
    tendsto_id.prodMk (h.comp (f.comp j.tendsto_atTop))
  refine ⟨ψ,?_⟩
  have b := ((g.pos t).comp p).prodMk_nhds ((g.stress t).comp p)
  rw [u,k] at b
  exact b

end Far

end

/-! ## Uniform convergence of both fields, including both ends -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {M C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
namespace Far
variable (e : Far z B)
include e

theorem uniform {S : Set ℝ} (k : IsCompact S) (P : Arc L A q K → ℝ → Prop)
    (f : ∀ {v : ℕ → Arc L A q K}, Far v B → ∀ t ∈ S, ∀ y : ℕ → ℝ,
      (∀ n, y n ∈ S) → Tendsto y atTop (𝓝 t) → ∀ᶠ n in atTop, P (v n) (y n)) :
    ∀ᶠ n in atTop, ∀ t ∈ S, P (z n) t := by
  by_contra h
  have g := frequently_atTop.mp (not_eventually.mp h)
  push Not at g
  choose φ u y j m using g
  obtain ⟨r,i,ψ,a,b⟩ := k.tendsto_subseq j
  have v := e.sub ((tendsto_atTop_mono u tendsto_id).comp a.tendsto_atTop)
  obtain ⟨n,d⟩ := (f v r i (y ∘ ψ) (fun n => j _) b).exists
  exact m (ψ n) d

theorem pair_uniform :
    TendstoUniformlyOn (fun n t => ((z n).motion.Y t,(z n).motion.W t))
      (fun t => ((↑(1-γ*t):ℂ),-(waveHeight t:ℂ))) atTop (Icc 0 endTime) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε p
  refine e.uniform isCompact_Icc (fun w t => dist ((↑(1-γ*t):ℂ),-(waveHeight t:ℂ))
    (w.motion.Y t,w.motion.W t)<ε) ?_
  intro v f t i y _ h
  have c : Continuous (fun t => ((↑(1-γ*t):ℂ),-(waveHeight t:ℂ))) := by
    have := Ray.height_cont
    fun_prop
  have k := ((c.tendsto t).comp h).dist (f.return_pair i h)
  rw [dist_self] at k
  exact k.eventually_lt_const p

theorem positive_at (j : t ∈ Ioo (0:ℝ) endTime) {y : ℕ → ℝ} (u : Tendsto y atTop (𝓝 t)) :
    Tendsto (fun n => ‖(z n).motion.W (y n)‖) atTop (𝓝 (waveHeight t)) := by
  have g := ((continuous_snd.tendsto _).comp (e.return_pair (Ioo_subset_Icc_self j) u)).norm
  simp only [Function.comp_def] at g
  rwa [norm_neg,Complex.norm_real,Real.norm_of_nonneg (Ray.height_pos j).le] at g

theorem lower_on {S : Set ℝ} (k : IsCompact S) (l : S ⊆ Ioo 0 endTime) (m : S.Nonempty) :
    ∃ d : ℝ, 0<d ∧ ∀ᶠ n in atTop, ∀ t ∈ S, d≤‖(z n).motion.W t‖ := by
  obtain ⟨s,i,g⟩ := k.exists_isMinOn m Ray.height_cont.continuousOn
  have p := Ray.height_pos (l i)
  refine ⟨waveHeight s/2,by positivity,e.uniform k (fun w t => waveHeight s/2≤‖w.motion.W t‖) ?_⟩
  intro v h t j y _ u
  have b : waveHeight s/2<waveHeight t :=
    (by linarith only [p] : waveHeight s/2<waveHeight s).trans_le (g j)
  exact ((h.positive_at (l j) u).eventually_const_lt b).mono (fun _ i => i.le)

end Far

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Far.departure
#print axioms ClosedSimilarity.Limits.Spiral.Far.return_pair
#print axioms ClosedSimilarity.Limits.Spiral.Far.pair_uniform
#print axioms ClosedSimilarity.Limits.Spiral.Far.lower_on
