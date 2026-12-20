import SolitonClassification.Ray.RadialReadout

/-! # A regular first-contact window for any continuous parameter box -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

def guide {X : Type} (c d : X → ℝ) (t : X) := (family (c t) (d t)).readout

namespace Bench

variable {L a m q : ℝ} (b : Bench L a m q)
include b

theorem strip {x : Shot} (n : Near x (L^3) m) {r : ℝ} (p : L ≤ r)
    (e : ∀ s ∈ Icc L r, |x.readout s| ≤ 2*q) : Strip x L r q := by
  refine ⟨b.base,p,b.pos,b.tiny,(n.jet_start b.base).trans b.size,?_⟩
  intro s hs
  rw [← x.read (b.base.trans hs.1)]
  exact e s hs

theorem begin_small {x : Shot} (n : Near x (L^3) m) : |x.readout L| < 2*q := by
  rw [x.read b.base]
  have p := b.pos
  have u := (x.jet L).AE.trans ((x.jet L).EW.trans ((n.jet_start b.base).trans b.size))
  by_contra! a
  have e := pow_le_pow_left₀ (by positivity : 0 ≤ 2*q) a 2
  rw [sq_abs] at e
  unfold Jet.A at u
  linarith only [u,e,sq_pos_of_pos p]

theorem regular {X : Type} [TopologicalSpace X] {K : Set X} {c d R : X → ℝ}
    (k : IsCompact K) (u : Continuous c) (v : Continuous d) (r : Continuous R)
    (w : ∀ t ∈ K, |c t| ≤ a ∧ |d t| ≤ a/1000 ∧ L ≤ R t) :
    Window.Regular (guide c d) L (2*q) R K := by
  have n (t) (p : t ∈ K) := b.launch.box (c t) (d t) (w t p).1 (w t p).2.1
  refine ⟨readC (u.comp continuous_fst) (v.comp continuous_fst) continuous_snd,
    r,k,fun t p => (w t p).2.2,fun t p => b.begin_small (n t p),?_⟩
  intro t p s hs j
  have z := b.strip (n t p) hs.1.1 hs.2.1
  have h := b.base.trans hs.1.1
  have i : |((family (c t) (d t)).jet s).u| = 2*q := by
    rw [← Shot.read _ h]
    exact hs.2.2.resolve_left j.ne
  obtain ⟨e,l,o⟩ := z.out i
  exact ⟨e,l,Shot.transfer _ h o⟩

end Bench

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Bench.regular
