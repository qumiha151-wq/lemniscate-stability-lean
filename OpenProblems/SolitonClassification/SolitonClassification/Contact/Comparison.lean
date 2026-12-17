import SolitonClassification.Contact.Charts
import SolitonClassification.Contact.Synchronization

/-! Contacts away from retracings and a uniform bound on a pair of short arcs. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace ClosedSimilarity.ShapeMoments.Contact
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section

open Shooting

/-- Remove coincidences that come from a complete change of label. -/
def contacts (Z W : Drawing) : Set (ℝ × ℝ) :=
  {p | Z.z p.1=W.z p.2 ∧ ¬∃ r, |r|=W.speed/Z.speed ∧
    ∀ t, W.z t=Z.z (p.1+r*(t-p.2))}

namespace Patch
variable {e : ℂ} (A B : Patch e)
def hits := contacts A.Z B.Z ∩ (A.arc ×ˢ B.arc)
def front (p : ℝ × ℝ) := A.Z.x e p.1
def places := A.front '' A.hits B

variable {A B} {p : ℝ × ℝ}

theorem axis_eq (h : p∈A.hits B) : A.front p=B.Z.x e p.2 := by
  unfold front Drawing.x
  rw [h.1.1]

theorem rep (h : p∈A.hits B) : A.back (A.front p)=p.1 ∧ B.back (A.front p)=p.2 :=
  ⟨A.backward h.2.1,by rw [axis_eq h,B.backward h.2.2]⟩

theorem contact_inj (A B : Patch e) : InjOn A.front (A.hits B) := by
  intro p hp q hq a
  apply Prod.ext
  · exact (rep hp).1.symm.trans ((congrArg A.back a).trans (rep hq).1)
  · exact (rep hp).2.symm.trans ((congrArg B.back a).trans (rep hq).2)

theorem at_place {x : ℝ} (d : x∈A.places B) :
    x∈A.domain ∧ x∈B.domain ∧ A.graph x=B.graph x := by
  obtain ⟨p,g,rfl⟩ := d
  refine ⟨⟨p.1,g.2.1,rfl⟩,⟨p.2,g.2.2,(axis_eq g).symm⟩,?_⟩
  simp only [graph,Function.comp_apply,(rep g).1,(rep g).2,Drawing.y,g.1.1]

theorem no_arc {a b : ℝ} (d : a∈A.places B) (w : a<b)
    (u : Icc a b ⊆ A.domain) (v : Icc a b ⊆ B.domain)
    (q : ∀ x∈Icc a b, A.graph x=B.graph x) : False := by
  have ha := left_mem_Icc.mpr w.le
  obtain ⟨x,_,hx,t⟩ := exists_seq_strictAnti_tendsto' w
  have f (i : ℕ) := u (Ioo_subset_Icc_self (hx i))
  have g (i : ℕ) := v (Ioo_subset_Icc_self (hx i))
  have za := (A.inv (u ha)).continuousAt.tendsto.comp t
  have zb := (B.inv (v ha)).continuousAt.tendsto.comp t
  have r : Tendsto (B.back ∘ x) atTop (𝓝[≠] B.back a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨zb,Eventually.of_forall fun i h => ?_⟩
    have e : B.back (x i)=B.back a := h
    have y := (B.inside (g i)).2
    rw [e,(B.inside (v ha)).2] at y
    exact (hx i).1.ne y
  have E : e≠0 := by
    intro j
    have i := A.start
    norm_num [Drawing.h,j] at i
  have p (i : ℕ) : A.Z.z (A.back (x i))=B.Z.z (B.back (x i)) := by
    apply mul_left_cancel₀ E
    exact Complex.ext ((A.inside (f i)).2.trans (B.inside (g i)).2.symm)
      (q _ (Ioo_subset_Icc_self (hx i)))
  have l := global_alignment A.Z.reg B.Z.reg za r p
  obtain ⟨z,h,rfl⟩ := d
  rw [(rep h).1,(rep h).2] at l
  exact h.1.2 l

end Patch

end

section

open Observation MvPolynomial Shooting
namespace Patch
variable {e : ℂ} {A B : Patch e} {a b δ : ℝ} {n : ℕ}

theorem window_length (l : 8*A.Z.L*A.ℓ≤δ) (r : 8*B.Z.L*B.ℓ≤δ)
    (y : a∈A.places B) (z : b∈A.places B) : 4*A.common B*(b-a)≤δ := by
  have h := A.diameter (at_place y).1 (at_place z).1
  have k := B.diameter (at_place y).2.1 (at_place z).2.1
  have p := A.Z.positive
  have q := B.Z.positive
  unfold common
  rcases le_total (A.Z.L/A.Z.speed) (B.Z.L/B.Z.speed) with d|d
  · rw [max_eq_right d]
    apply (mul_le_mul_of_nonneg_left k (mul_nonneg (by norm_num) (div_pos B.Z.length_pos q).le)).trans
    rw [show 4*(B.Z.L/B.Z.speed)*(2*B.Z.speed*B.ℓ)=8*B.Z.L*B.ℓ by field_simp; ring]
    exact r
  · rw [max_eq_left d]
    apply (mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) (div_pos A.Z.length_pos p).le)).trans
    rw [show 4*(A.Z.L/A.Z.speed)*(2*A.Z.speed*A.ℓ)=8*A.Z.L*A.ℓ by field_simp; ring]
    exact l

theorem local_quota (l : 8*A.Z.L*A.ℓ≤δ) (r : 8*B.Z.L*B.ℓ≤δ)
    (nz : 0<n) (law : Observation.Rule system det 2 δ n) :
    (A.hits B).encard≤(↑n:ℕ∞) := by
  rw [←(A.contact_inj B).encard_image]
  change (A.places B).encard≤_
  by_contra! many
  have w : (↑(n+1):ℕ∞)≤(A.places B).encard := by
    simpa only [Nat.cast_succ] using ENat.natCast_add_one_le_iff.mpr many
  obtain ⟨x,j,g⟩ := choose_points w
  let a := x 0
  let b := x (Fin.last n)
  have p : a∈A.places B := g 0
  have q : b∈A.places B := g _
  have m : a<b := j (show (0:Fin (n+1)) < Fin.last n by exact nz)
  have s := window_length l r p q
  have v : Icc a b ⊆ A.domain := A.interval.out (at_place p).1 (at_place q).1
  have u : Icc a b ⊆ B.domain := B.interval.out (at_place p).2.1 (at_place q).2.1
  have z : Zeros (A.gap B) a b (n+1) :=
    ⟨x,j,fun i => ⟨⟨j.monotone (Fin.zero_le i),j.monotone (Fin.le_last i)⟩,
      sub_eq_zero.mpr (at_place (g i)).2.2⟩⟩
  have d := z.descend
    (v:=fun y => eval (A.state B y) det) (r:=fun y => (A.H y * B.H y)⁻¹)
    (fun _ t => gap_rate (v t) (u t))
    (fun _ t => inv_ne_zero (mul_ne_zero (A.nonzero (v t)) (B.nonzero (u t))))
  have h := law (r:=A.pace B) (z:=A.state B) s (fun _ t => moving (v t) (u t))
    (fun _ t => progresses (v t) (u t)) (fun _ t => pace_cap (v t) (u t)) (fun x _ => A.compact B x) d
  apply no_arc p m v u
  intro t ht
  have len := control (s:=a) (t:=t) (A:=0)
    (z:=A.gap B) (w:=fun y => (A.H y * B.H y)⁻¹ * eval (A.state B y) det)
    (fun _ h' => gap_rate (v (uIcc_subset_Icc (left_mem_Icc.mpr m.le) ht h'))
      (u (uIcc_subset_Icc (left_mem_Icc.mpr m.le) ht h')))
    (fun y h' => by simp [h y (uIcc_subset_Icc (left_mem_Icc.mpr m.le) ht h')])
  simpa [gap,(at_place p).2.2,sub_eq_zero] using len

end Patch

end

end ClosedSimilarity.ShapeMoments.Contact
