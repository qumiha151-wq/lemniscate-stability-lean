import SolitonClassification.Families.Universal

/-! # Analytic description of the canonical data -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting

def normalized (w : Signature × ℝ) := (w.1,w.2*w.1 0)

def critical (w : Signature × ℝ) :=
  route w.1 (w.2*w.1 0) .v

def winner := {w : Signature × ℝ | selected w.1 (w.2*w.1 0)}

theorem critical_an : ContDiff ℝ ω critical := by
  have e : ContDiff ℝ ω normalized := by unfold normalized;fun_prop
  exact contDiff_pi.mp (route_analytic.comp e) .v

theorem tangent_an : ContDiff ℝ ω (fun w : Signature × ℝ => tangential w.1 w.2) := by
  have r (i : Slot) : ContDiff ℝ ω (fun w : Signature × ℝ => route w.1 w.2 i) :=
    contDiff_pi.mp route_analytic i
  unfold tangential
  dsimp only
  fun_prop

theorem normal_an : ContDiff ℝ ω (fun w : Signature × ℝ => normal w.1 w.2) := by
  have r (i : Slot) : ContDiff ℝ ω (fun w : Signature × ℝ => route w.1 w.2 i) :=
    contDiff_pi.mp route_analytic i
  unfold normal
  dsimp only
  fun_prop

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting

theorem winner_tame : Tame winner := by
  have k : Tame {w : Signature × ℝ | selected w.1 w.2} := by
    unfold selected
    refine Tame.lex (contDiff_pi.mp route_analytic .k) (by fun_prop)
      (Tame.lex tangent_an (by fun_prop) (Tame.le normal_an (by fun_prop)))
  exact k.precomp (p:=normalized) (by unfold normalized;fun_prop)

def returns := {p : Signature | 0<p 0 ∧ residualSq p=0}

theorem return_tame : Tame returns := by
  have g : ContDiff ℝ ω residualSq := contDiff_iff_contDiffAt.mpr
    (fun x => (residual_analytic x (mem_univ _)).contDiffAt)
  exact (Tame.lt contDiff_const (contDiff_apply ℝ ℝ 0)).inter (Tame.equation g)

theorem fixed_tame : Tame {p | equilibrium p} := by
  unfold equilibrium
  refine Tame.and (Tame.equal (by fun_prop) (by fun_prop))
    (Tame.and (Tame.equal (by fun_prop) (by fun_prop))
      (Tame.equal (by fun_prop) (by fun_prop)))

theorem moving_open : IsOpen {p | ¬equilibrium p} := by
  have u : IsClosed {p | equilibrium p} := by
    change IsClosed ({p : Signature | p 4= -(p 2^3/2)} ∩
      ({p : Signature | p 1=p 2*p 3} ∩ {p : Signature | p 2^4=2}))
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    all_goals apply isClosed_eq <;> fun_prop
  exact u.isOpen_compl

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting

def moving := returns ∩ {p | ¬equilibrium p}

theorem nonflat (p : Signature) (k : p∈moving) : ¬∀ t : ℝ,critical (p,t)=0 := by
  intro h
  have q (s : ℝ) : route p s .v=0 := by
    have j := h (s/p 0)
    simpa only [critical,div_mul_cancel₀ _ k.1.1.ne'] using j
  obtain ⟨m,j,e⟩ := realizes k.1.1 k.1.2
  refine k.2 ?_
  rw [←e,equilibrium_iff j,flat_iff_v]
  intro s
  specialize q s
  rw [←e,from_anchor j] at q
  exact q

theorem scaled_compare {p : Signature} (l : 0<p 0) :
    (∀ t ∈ Icc (0:ℝ) 1,critical (p,t)=0 → (p,t) ∈ winner) ↔
    ∀ t∈stationary p,selected p t := by
  constructor
  · intro h t ht
    have i : t/p 0∈Icc (0:ℝ) 1 := ⟨div_nonneg ht.1.1 l.le,(div_le_one l).mpr ht.1.2⟩
    specialize h (t/p 0) i
    simp only [critical,winner,mem_ofPred_eq,div_mul_cancel₀ _ l.ne'] at h
    exact h ht.2
  · intro h t ht r
    exact h (t*p 0) ⟨⟨mul_nonneg ht.1 l.le,mul_le_of_le_one_left l.le ht.2⟩,r⟩

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting

/-- The global canonical slice. The lexicographic condition is checked
at every critical point, including ties and zeros of high multiplicity. -/
theorem canonical_tame : Tame {p | Canonical p} := by
  have a : Tame moving := return_tame.inter (Tame.opened moving_open)
  have q := test_all (K:=Icc (0:ℝ) 1) isCompact_Icc critical_an winner_tame a nonflat
  have b : Tame {p : Signature | p 1=0} := Tame.equation (contDiff_apply ℝ ℝ 1)
  have d := (return_tame.inter (fixed_tame.inter b)).union q
  convert d using 1
  ext p
  simp only [mem_union,mem_inter_iff,moving,returns,mem_ofPred_eq,Canonical]
  by_cases h : 0<p 0
  · rw [scaled_compare h];tauto
  · simp [h]

theorem canonical_atlas : Atlas 5 {p | Canonical p} := by
  have e : Module.finrank ℝ Signature=5 := by
    unfold Signature;rw [Module.finrank_pi,Fintype.card_fin]
  exact Atlas.mono canonical_tame.atlas e.le

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting

def lineData : Signature := fun i => if i=0 then 1 else 0

def straight (t : ℝ) : E
  | .x => t
  | .tx => 1
  | _ => 0

theorem line_not_closed : residualSq lineData≠0 := by
  have d (t : ℝ) : HasDerivAt straight (F (Shooting.coeff lineData) (straight t)) t := by
    rw [hasDerivAt_pi]
    intro i
    cases i <;> norm_num +decide [field,F,Shooting.coeff,lineData,straight,last] <;>
      first | exact hasDerivAt_const _ _ | exact hasDerivAt_id' _
  have m : initial lineData=straight 0 := by
    funext i;cases i <;> norm_num +decide [initial,lineData,straight]
  intro e
  have p := (return_iff lineData).mp e
  rw [route,m,sole d] at p
  have a := congrFun p .x
  norm_num +decide [straight,lineData] at a

end ClosedSimilarity.Families

namespace ClosedSimilarity.Families

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting

/-- Analytic continuation rules out any open set of closed data. -/
theorem no_interior : interior {p | Canonical p}=∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro p hp
  have z : residualSq =ᶠ[𝓝 p] (fun _ => 0) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hp] with _ h using h.2.1
  have q := residual_analytic.eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_const) isPreconnected_univ (mem_univ p) z
  exact line_not_closed (q (mem_univ lineData))

theorem four : Atlas 4 {p | Canonical p} := by
  have e : Module.finrank ℝ Signature=5 := by
    unfold Signature;rw [Module.finrank_pi,Fintype.card_fin]
  exact Atlas.mono (canonical_tame.thin no_interior) (by rw [e])

end ClosedSimilarity.Families

#print axioms ClosedSimilarity.Families.critical_an
#print axioms ClosedSimilarity.Families.tangent_an
#print axioms ClosedSimilarity.Families.normal_an
#print axioms ClosedSimilarity.Families.winner_tame
#print axioms ClosedSimilarity.Families.return_tame
#print axioms ClosedSimilarity.Families.fixed_tame
#print axioms ClosedSimilarity.Families.moving_open
#print axioms ClosedSimilarity.Families.nonflat
#print axioms ClosedSimilarity.Families.scaled_compare
#print axioms ClosedSimilarity.Families.canonical_tame
#print axioms ClosedSimilarity.Families.canonical_atlas
#print axioms ClosedSimilarity.Families.line_not_closed
#print axioms ClosedSimilarity.Families.no_interior
#print axioms ClosedSimilarity.Families.four
