import SolitonClassification.Contact.Local
import SolitonClassification.Contact.Comparison
import SolitonClassification.Contact.Cover

/-! Orientation, the short-arc estimate and the universal constants 16 and 13. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace ClosedSimilarity.ShapeMoments.Contact
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section

theorem orient_regular {z : ℝ → Index → ℝ} {r f μ t : ℝ}
    (e : |r|=1) (u : |f|=1) (y : z t .flip=f) (p : z t .h≠0)
    (d : ∀ i, HasDerivAt (fun s => z s i)
      (μ*(z t .h)⁻¹*flow (1/2) (z t) i) t)
    (v : (orient r f (z t)).Range) :
    Explicit.State.Regular (fun s => orient r f (z s)) t μ := by
  refine ⟨v,((d .h).const_mul r).continuousAt,?_,?_,?_,?_,?_,?_,?_⟩
  · apply ((d .v).const_mul r).congr_deriv
    simp only [orient,flow,y]
    field_simp
  · apply ((d .k).const_mul (r*f)).congr_deriv
    simp only [orient,flow]
    rw [←abs_one] at e
    rcases abs_eq_abs.mp e with rfl|rfl <;> simp only [one_mul,neg_mul,inv_neg] <;> ring
  · apply ((d .j).const_mul f).congr_deriv
    simp only [orient,flow,Explicit.State.second]
    rw [←abs_one] at e u
    rcases abs_eq_abs.mp e with rfl|rfl <;>
      rcases abs_eq_abs.mp u with rfl|rfl <;> simp only [one_mul,neg_mul,inv_neg] <;> ring
  · apply ((d .w).const_mul (r*f)).congr_deriv
    simp only [orient,flow,Explicit.State.q]
    rw [←abs_one] at e
    rcases abs_eq_abs.mp e with rfl|rfl <;> simp only [one_mul,neg_mul,inv_neg] <;> ring
  · apply ((d .u).const_mul r).congr_deriv
    simp only [orient,flow,Explicit.State.p]
    rw [←abs_one] at e u
    rcases abs_eq_abs.mp e with rfl|rfl <;>
      rcases abs_eq_abs.mp u with rfl|rfl <;> simp only [one_mul,neg_mul,inv_neg] <;> ring
  · apply (d .a).congr_deriv
    simp [flow]
  · apply ((d .b).const_mul f).congr_deriv
    simp [flow]

namespace Patch
variable {e : ℂ} (A : Patch e) {μ t : ℝ}

theorem oriented (a : 16*A.Z.L*A.ℓ≤1) (b : 6*A.Z.L≤μ*A.Z.speed) (p : 0<μ)
    (h : t∈A.domain) : Explicit.State.Regular (A.read μ) t μ :=
  orient_regular (z:=A.data (μ*A.Z.speed)) A.unit_dir A.Z.flip rfl (A.nonzero h)
    (A.stream p h) (A.safety a b h)

end Patch

end

section

open Observation
namespace Patch

variable {e : ℂ} {A B : Patch e}

theorem thirteen (l : 16*A.Z.L*A.ℓ≤1) (r : 16*B.Z.L*B.ℓ≤1) :
    (A.hits B).encard ≤ (↑(13:ℕ):ℕ∞) := by
  rw [←(A.contact_inj B).encard_image]
  change (A.places B).encard≤_
  by_contra! many
  have w : (↑(13+1:ℕ):ℕ∞)≤(A.places B).encard := by
    rw [Nat.cast_add,Nat.cast_one]
    exact ENat.natCast_add_one_le_iff.mpr many
  obtain ⟨x,j,g⟩ := choose_points w
  let a := x 0
  let b := x (Fin.last 13)
  have p : a∈A.places B := g 0
  have q : b∈A.places B := g _
  have m : a<b := j (show (0:Fin (13+1)) < Fin.last 13 by decide)
  have s := window_length (δ:=1/2) (by linarith only [l]) (by linarith only [r]) p q
  have v : Icc a b ⊆ A.domain := A.interval.out (at_place p).1 (at_place q).1
  have u : Icc a b ⊆ B.domain := B.interval.out (at_place p).2.1 (at_place q).2.1
  have z : Zeros (A.gap B) a b (13+1) :=
    ⟨x,j,fun i => ⟨⟨j.monotone (Fin.zero_le i),j.monotone (Fin.le_last i)⟩,
      sub_eq_zero.mpr (at_place (g i)).2.2⟩⟩
  let μ := 6*A.common B
  have d : 0<μ := mul_pos (by norm_num) (A.large B)
  have f : 6*A.Z.L ≤ μ*A.Z.speed := by unfold μ;linarith only [A.left B]
  have h : 6*B.Z.L ≤ μ*B.Z.speed := by unfold μ;linarith only [A.right B]
  have J : ∀ t∈Icc a b, (A.read μ t).Aligned (B.read μ t) :=
    fun t _ => (A.norm_square t μ).trans (B.norm_square t μ).symm
  have wt : μ*(5/4)*(b-a)<1 := by unfold μ;linarith only [s]
  apply no_arc p m v u
  have E := Explicit.State.fourteen (fun _ i => A.oriented l f d (v i))
    (fun _ i => B.oriented r h d (u i)) d J (f:=A.gap B) (fun t ht => by
      rw [A.ratio,B.ratio]
      exact (A.dy (v ht)).sub (B.dy (u ht))) wt z
  exact fun t ht => sub_eq_zero.mp (E t ht)

end Patch

end

section

/-- Completely explicit contact bound between arbitrary placements,
with no dependence on scales or relative angle. -/
theorem explicit : Universal 16 13 := by
  have g (Z : Drawing) : 16*Z.L*(1/(16*Z.L))≤1 := by
    have p := Z.length_pos
    field_simp
    exact le_rfl
  refine assemble (by norm_num) (by decide) ?_
  intro Z W s t
  obtain ⟨e,_,E,q,u⟩ := common_axis (Z.unit s) (W.unit t)
  have z := Z.length_pos
  have w := W.length_pos
  let A : Patch e := ⟨Z,s,1/(16*Z.L),by positivity,E,q,by linarith only [g Z]⟩
  let B : Patch e := ⟨W,t,1/(16*W.L),by positivity,E,u,by linarith only [g W]⟩
  apply le_trans _ (Patch.thirteen (A:=A) (B:=B) (g Z) (g W))
  exact encard_mono (fun _ h => ⟨h.1.1,h.1.2,h.2⟩)

end

end ClosedSimilarity.ShapeMoments.Contact
