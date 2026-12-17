import SolitonClassification.ArcCount
import SolitonClassification.Contact.Comparison

/-! A finite product cover and the universal contact bound. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace ClosedSimilarity.ShapeMoments.Contact
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section

variable {X : Type} (f : X → ℝ) (S : Set X) {w : ℝ} {n : ℕ}

def strip (a b : ℝ) := S ∩ f ⁻¹' Icc a b

theorem paste (v : ∀ a, (strip f S a (a+w)).encard≤(↑n:ℕ∞)) (m : ℕ) :
    (strip f S 0 (((m:ℝ)+1)*w)).encard ≤ (↑((m+1)*n:ℕ):ℕ∞) := by
  induction m with
  | zero => simpa using v 0
  | succ m h =>
    let a := ((m:ℝ)+1)*w
    let b := (((↑(m+1:ℕ)):ℝ)+1)*w
    have j : b=a+w := by unfold b a;push_cast;ring
    have c : strip f S 0 b ⊆ strip f S 0 a ∪ strip f S a (a+w) := by
      rintro x ⟨p,q⟩
      rcases le_total (f x) a with g|g
      · exact Or.inl ⟨p,q.1,g⟩
      · exact Or.inr ⟨p,g,q.2.trans j.le⟩
    apply (encard_mono c).trans
    apply (encard_union_le _ _).trans
    convert add_le_add h (v a) using 1
    rw [Nat.add_mul (m+1) 1,one_mul,Nat.cast_add]

theorem strip_count {L : ℝ} (h : 0<w)
    (v : ∀ a, (strip f S a (a+w)).encard≤(↑n:ℕ∞)) :
    (strip f S 0 L).encard≤(↑((⌊L/w⌋₊+1)*n:ℕ):ℕ∞) := by
  have d := (div_lt_iff₀ h).mp (Nat.lt_floor_add_one (L/w))
  exact (encard_mono (fun _ g => ⟨g.1,g.2.1,g.2.2.trans d.le⟩ :
    strip f S 0 L ⊆ strip f S 0 (((⌊L/w⌋₊:ℝ)+1)*w))).trans (paste f S v _)

end

section

def markedPairs (Z W : Drawing) :=
  contacts Z W ∩ (Icc 0 Z.L ×ˢ Icc 0 W.L)

def budget (C : ℝ) (n : ℕ) (L M : ℝ) :=
  (⌊C*L^2⌋₊+1) * ((⌊C*M^2⌋₊+1)*n)

structure Universal (C : ℝ) (n : ℕ) : Prop where
  positive : 0<C
  nonzero : 0<n
  valid : ∀ Z W : Drawing, (markedPairs Z W).encard ≤ (↑(budget C n Z.L W.L):ℕ∞)

theorem assemble {C : ℝ} {n : ℕ} (pos : 0<C) (d : 0<n)
    (v : ∀ (Z W : Drawing) (s t : ℝ),
       (strip Prod.snd (strip Prod.fst (contacts Z W) s (s+1/(C*Z.L))) t (t+1/(C*W.L))).encard ≤ (↑n:ℕ∞)) :
    Universal C n := by
  refine ⟨pos,d,fun Z W => ?_⟩
  have a := Z.length_pos
  have b := W.length_pos
  have h (s : ℝ) :
      (strip Prod.snd (strip Prod.fst (contacts Z W) s (s+1/(C*Z.L))) 0 W.L).encard ≤
        (↑((⌊C*W.L^2⌋₊+1)*n:ℕ):ℕ∞) := by
    have r := strip_count (L:=W.L) Prod.snd _ (by positivity) (v Z W s)
    rw [show W.L/(1/(C*W.L))=C*W.L^2 by field_simp] at r
    exact r
  have k (s : ℝ) :
      (strip Prod.fst (strip Prod.snd (contacts Z W) 0 W.L) s (s+1/(C*Z.L))).encard ≤
        (↑((⌊C*W.L^2⌋₊+1)*n:ℕ):ℕ∞) := by
    apply le_trans _ (h s)
    exact encard_mono (fun p g => ⟨⟨g.1.1,g.2⟩,g.1.2⟩)
  have t := strip_count (L:=Z.L) Prod.fst _ (by positivity) k
  rw [show Z.L/(1/(C*Z.L))=C*Z.L^2 by field_simp] at t
  exact (encard_mono (fun _ g => ⟨⟨g.1,g.2.2⟩,g.2.1⟩ :
    markedPairs Z W ⊆ strip Prod.fst (strip Prod.snd (contacts Z W) 0 W.L) 0 Z.L)).trans t

/-- One constant and one local contact order for every pair of drawings. -/
theorem universal : ∃ C n, Universal C n := by
  obtain ⟨δ,p,n,k,r⟩ := Observation.window system det 2
  let C := max 8 (8/δ)
  have c : 8≤C := le_max_left _ _
  have d : 0<C := by linarith
  have a : 8/δ≤C := le_max_right _ _
  have g (Z : Drawing) :
      8*Z.L*(1/(C*Z.L))≤1 ∧ 8*Z.L*(1/(C*Z.L))≤δ := by
    have v := Z.length_pos
    rw [show 8*Z.L*(1/(C*Z.L))=8/C by field_simp]
    constructor
    · exact (div_le_iff₀ d).mpr (by simpa using c)
    · rw [div_le_iff₀ d,mul_comm]
      exact (div_le_iff₀ p).mp a
  refine ⟨C,n,assemble d k ?_⟩
  intro Z W s t
  obtain ⟨e,_,E,q,u⟩ := common_axis (Z.unit s) (W.unit t)
  have z := Z.length_pos
  have w := W.length_pos
  let A : Patch e := ⟨Z,s,1/(C*Z.L),by positivity,E,q,(g Z).1⟩
  let B : Patch e := ⟨W,t,1/(C*W.L),by positivity,E,u,(g W).1⟩
  apply le_trans _ (Patch.local_quota (A:=A) (B:=B) (g Z).2 (g W).2 k r)
  exact encard_mono (fun _ h => ⟨h.1.1,h.1.2,h.2⟩)

end

end ClosedSimilarity.ShapeMoments.Contact
