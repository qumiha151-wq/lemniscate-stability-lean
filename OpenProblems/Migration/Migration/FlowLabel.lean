import Migration.WaveEntropy
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Module

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

/-- A change of the space label, including the two mixed derivatives.
    The time variable has not yet been rescaled here. -/
structure Label where
  a : ℝ → ℝ → ℝ
  m : ℝ → ℝ → ℝ
  β : ℝ → ℝ → ℝ
  dm : ℝ → ℝ → ℝ
  pos : ∀ t q, 0 < m t q
  space : ∀ t q, HasDerivAt (a t) (m t q) q
  time : ∀ t q, HasDerivAt (fun r => a r q) (m t q * β t q) t
  xt : ∀ t q, HasDerivAt (fun r => m r q) (dm t q) t
  tx : ∀ t q, HasDerivAt (fun z => m t z * β t z) (dm t q) q

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Joint derivative in the unscaled time and the material label. -/
def Total (Y : ℝ → ℝ → E) (r x : ℝ) (V G : E) : Prop :=
  ∃ L : (ℝ × ℝ) →L[ℝ] E, HasFDerivAt (fun p : ℝ × ℝ => Y p.1 p.2) L (r,x) ∧
    ∀ e f, L (e,f) = e • V + f • G

variable {Y : ℝ → ℝ → E} {r x : ℝ} {V G : E}

theorem Total.along (h : Total Y r x V G) {s a : ℝ → ℝ} {t b c : ℝ}
    (hs : HasDerivAt s b t) (ha : HasDerivAt a c t) (s0 : s t = r) (a0 : a t = x) :
    HasDerivAt (fun u => Y (s u) (a u)) (b • V + c • G) t := by
  obtain ⟨L,d,e⟩ := h
  rw [← s0,← a0] at d
  rw [← e]
  exact d.comp_hasDerivAt t (hs.prodMk ha)

theorem Total.spatial (h : Total Y r x V G) : HasDerivAt (Y r) G x := by
  simpa only [zero_smul,one_smul,zero_add] using
    h.along (hasDerivAt_const x r) (hasDerivAt_id' x) rfl rfl

structure Clock where
  A : ℝ → ℝ
  α : ℝ → ℝ
  t : ℝ → ℝ
  pos : ∀ r, 0 < A r
  size : ∀ r, HasDerivAt A (α r * A r) r
  time : ∀ r, HasDerivAt t (A r ^ 4) r

def pull (c : Clock) (l : Label) (Y : ℝ → ℝ → E) (r q : ℝ) :=
  (c.A r)⁻¹ • Y (c.t r) (l.a r q)

theorem space (c : Clock) (l : Label) (r q : ℝ)
    (h : Total Y (c.t r) (l.a r q) V G) :
    HasDerivAt (pull c l Y r) ((c.A r)⁻¹ • (l.m r q • G)) q :=
  (h.spatial.scomp q (l.space r q)).const_smul _

theorem time (c : Clock) (l : Label) (r q : ℝ)
    (h : Total Y (c.t r) (l.a r q) V G) :
    HasDerivAt (fun u => pull c l Y u q)
      ((c.A r ^ 3) • V - c.α r • pull c l Y r q +
        l.β r q • ((c.A r)⁻¹ • (l.m r q • G))) r := by
  have d := h.along (c.time r) (l.time r q) rfl rfl
  have u := (c.pos r).ne'
  convert ((c.size r).inv u).smul d using 1 <;> try rfl
  unfold pull
  simp only [smul_add,smul_smul,Pi.inv_apply]
  rw [show (c.A r)⁻¹*c.A r^4=c.A r^3 by field_simp,
    show -(c.α r*c.A r)/c.A r^2 = -(c.α r*(c.A r)⁻¹) by field_simp]
  module

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.Total.along
#print axioms MigrationGeometry.Chart.space
#print axioms MigrationGeometry.Chart.time
