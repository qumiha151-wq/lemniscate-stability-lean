import SolitonClassification.ArcRolle
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Jet

variable {A : ℝ} (z : Jet A)

def roots (a b : ℝ) := {s | s∈Icc a b ∧ z.f s=0}

theorem three (ne : ¬ ∀ s, z.f s=0) {a b : ℝ} (w : b-a ≤ step A) :
    (z.roots a b).encard ≤ (↑(3:ℕ) : ℕ∞) := by
  by_contra! h
  have n : (↑(4:ℕ):ℕ∞) ≤ (z.roots a b).encard := by
    simpa only [Nat.cast_succ] using (ENat.natCast_add_one_le_iff.mpr h)
  obtain ⟨S,hS,c⟩ := exists_subset_encard_eq n
  have d := finite_of_encard_eq_coe c
  have a₀ : d.toFinset.card=4 := by
    rw [d.encard_eq_coe_toFinset_card] at c
    exact_mod_cast c
  let e := d.toFinset.orderEmbOfFin a₀
  have k (i : Fin 4) : e i∈z.roots a b :=
    hS (d.mem_toFinset.mp (d.toFinset.orderEmbOfFin_mem a₀ i))
  have u : e 0<e 1 := e.strictMono (by decide)
  have v : e 1<e 2 := e.strictMono (by decide)
  have t : e 2<e 3 := e.strictMono (by decide)
  apply ne
  exact z.four_roots (by linarith [(k 3).1.2,(k 0).1.1]) u v t
    (k 0).2 (k 1).2 (k 2).2 (k 3).2

theorem count (ne : ¬ ∀ s, z.f s=0) (n : ℕ) :
    (z.roots 0 (((n:ℝ)+1)*step A)).encard ≤ (↑((n+1)*3:ℕ) : ℕ∞) := by
  induction n with
  | zero =>
    simpa using z.three ne (show step A-0 ≤ step A by simp)
  | succ n ih =>
    let a := ((n:ℝ)+1)*step A
    let b := ((↑(n+1:ℕ):ℝ)+1)*step A
    have p : b-a=step A := by unfold a b;push_cast;ring
    have sub : z.roots 0 b ⊆ z.roots 0 a ∪ z.roots a b := by
      intro s hs
      rcases le_total s a with h|h
      · exact Or.inl ⟨⟨hs.1.1,h⟩,hs.2⟩
      · exact Or.inr ⟨⟨h,hs.1.2⟩,hs.2⟩
    apply (encard_mono sub).trans
    apply (encard_union_le _ _).trans
    convert add_le_add ih (z.three ne p.le) using 1
    rw [Nat.add_mul (n+1) 1,one_mul,Nat.cast_add]

def limit (A M : ℝ) : ℕ := (⌊4*A*M⌋₊+1)*3

theorem bounded_roots (ne : ¬ ∀ s, z.f s=0) (M : ℝ) :
    (z.roots 0 M).encard ≤ (↑(limit A M):ℕ∞) := by
  have u : M≤((⌊4*A*M⌋₊:ℝ)+1)*step A := by
    have p : 0<4*A := by linarith [z.pos]
    rw [step,←mul_div_assoc,mul_one,le_div_iff₀ p,mul_comm M]
    exact (Nat.lt_floor_add_one _).le
  apply le_trans _ (z.count ne ⌊4*A*M⌋₊)
  exact encard_mono (fun _ h => ⟨⟨h.1.1,h.1.2.trans u⟩,h.2⟩)

end Jet

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Jet.three
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Jet.bounded_roots
