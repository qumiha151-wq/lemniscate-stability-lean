import Migration.Carrier.ChordLower

/-! # Injectivity on one whole period and reduction to half-period chords -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Chord
variable {E : Type} [TopologicalSpace E] {Y Z : E → ℝ → ℂ} {D : ℝ}
  {s t r h : ℝ} {i : E}

theorem injective_period {X : ℝ → ℂ} {L : ℝ}
    (p : Function.Periodic X (2*L))
    (b : ∀ s, ∀ h ∈ Ioc 0 L, X (s+h) ≠ X s) (x : ℝ) :
    InjOn X (Ico x (x+2*L)) := by
  have k {a d : ℝ} (u : a ∈ Ico x (x+2*L)) (v : d ∈ Ico x (x+2*L)) (e : a < d) :
      X a ≠ X d := by
    rcases le_total (d-a) L with l|l
    · have j := b a (d-a) ⟨sub_pos.mpr e,l⟩
      rw [add_sub_cancel] at j
      exact j.symm
    have j := b d (a+2*L-d) ⟨by linarith [u.1,v.2],by linarith⟩
    rw [add_sub_cancel,p a] at j
    exact j
  intro s a t d q
  exact le_antisymm (le_of_not_gt fun l => k d a l q.symm)
    (le_of_not_gt fun l => k a d l q)

theorem period_shift {X : ℝ → ℂ} (p : Function.Periodic X (2*π)) (h : ℝ) :
    Function.Periodic (fun s => X (s+h) - X s) (2*π) := by
  intro s
  simp only [add_right_comm s (2*π) h,p s,p (s+h)]

theorem closed_family (c : Continuous (Function.uncurry Y)) (d : Continuous (Function.uncurry Z))
    (u : ∀ i s, HasDerivAt (Y i) (Z i s) s) (r : ∀ i s, Z i s ≠ 0)
    (p : ∀ i, Function.Periodic (Y i) (2*π)) (a : ∀ i, InjOn (Y i) (Ico 0 (2*π))) :
    Family Y Z π := by
  refine ⟨pi_pos,c,d,u,r,?_,fun i => period_shift (p i),?_⟩
  · intro i s
    have v := deriv_comp_add_const (Y i) (2*π) s
    rw [show (fun x => Y i (x+2*π)) = Y i from funext (p i),
      (u i s).deriv,(u i (s+2*π)).deriv] at v
    exact v.symm
  intro i s h k e
  obtain ⟨v,b,w⟩ := (period_shift (p i) h).exists_mem_Ico period_pos s 0
  rw [zero_add] at b
  have j : Y i (s+h)-Y i s = Y i (v+h)-Y i v := w
  rw [e,sub_self,eq_comm,sub_eq_zero] at j
  by_cases z : v+h < 2*π
  · have t := a i (show v+h ∈ Ico 0 (2*π) from ⟨by linarith [b.1,k.1],z⟩) b j
    linarith [k.1]
  have y : Y i (v+h-2*π) = Y i v := by
    rw [← p i (v+h-2*π),sub_add_cancel,j]
  have t := a i (show v+h-2*π ∈ Ico 0 (2*π) from
    ⟨by linarith,by linarith [pi_pos,b.2,k.2]⟩) b y
  linarith [k.2,pi_pos]

end Chord

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Chord.closed_family
#print axioms MigrationGeometry.Carrier.Chord.injective_period
