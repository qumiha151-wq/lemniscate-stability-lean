import SolitonClassification.MomentRecover

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {M e : ℚ} {m : Marked} {n : ℕ}

/-- The same finite table encodes position, tangent, curvature
and the arclength derivative of curvature. -/
abbrev Chart (n : ℕ) := Fin (n+1) → Slot → ℚ
def mesh (i : Fin (n+1)) : ℚ := (i.val:ℚ)/n
def Checked (M : ℚ) (a : Signature) (e : ℚ) (Z : Chart n) :=
  ∀ i j, Approx M a (entry (mesh i) j) e (Z i j)

theorem checked_exists (h : m.Standard) (l : m.curve.period≤(M:ℝ))
    (he : 0<e) (n : ℕ) : ∃ Z : Chart n, Checked M m.signature e Z := by
  choose Z z using fun i : Fin (n+1) => fun j : Slot =>
    arbitrary_accuracy h.toAnchored h.reduced l (entry (mesh i) j) he
  exact ⟨Z,z⟩

theorem mesh_close (hn : 0<n) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    ∃ i : Fin (n+1), |t-mesh i| ≤ 1/(n:ℝ) := by
  have g : (0:ℝ)<n := by exact_mod_cast hn
  have w := Nat.floor_le (mul_nonneg ht.1 g.le)
  let a := ⌊t*n⌋₊
  have d : a≤n := Nat.cast_le (α:=ℝ) |>.mp
    (w.trans (mul_le_of_le_one_left g.le ht.2))
  refine ⟨⟨a,Nat.lt_succ_of_le d⟩,?_⟩
  simp only [mesh,Rat.cast_div,Rat.cast_natCast]
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ g).mpr w)),sub_le_iff_le_add,←add_div,
    le_div_iff₀ g,add_comm]
  exact (Nat.lt_floor_add_one (t*n)).le

theorem chart_bound (h : m.Standard) (l : m.curve.period≤(M:ℝ))
    {Z : Chart n} (z : Checked M m.signature e Z)
    (t : ℝ) (i : Fin (n+1)) (j : Slot) :
    |m.travel t j-Z i j| < (ceiling M:ℚ)* |t-mesh i|+e := by
  have g := (approx_iff h.toAnchored h.reduced l _ _ _).mp (z i j)
  have v : |m.travel (mesh i) j - Z i j| < (e:ℝ) := by
    rw [val_entry] at g
    exact g
  rw [cast_ceiling]
  have f := ((Marked.size_of_length h.toAnchored h.reduced l).space_sample j).2.1 (mesh i) t
  exact (abs_sub_le _ _ _).trans_lt (add_lt_add_of_le_of_lt f v)

/-- Each table carries a uniform geometric error bound at every
arclength fraction, including between sample points. -/
theorem chart_uniform (h : m.Standard) (l : m.curve.period≤(M:ℝ))
    {Z : Chart n} (z : Checked M m.signature e Z) (hn : 0<n)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    ∃ i : Fin (n+1), ∀ j, |m.travel t j-Z i j| < (ceiling M:ℚ)/(n:ℝ)+e := by
  obtain ⟨i,b⟩ := mesh_close hn ht
  have p : 0<M := Rat.cast_pos.mp (m.curve.period_pos.trans_le l)
  have q : (0:ℝ)<(ceiling M:ℚ) := Rat.cast_pos.mpr (cap_positive p)
  refine ⟨i,fun j => (chart_bound h l z t i j).trans_le ?_⟩
  rw [div_eq_mul_one_div]
  exact add_le_add (mul_le_mul_of_nonneg_left b q.le) le_rfl

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.checked_exists
#print axioms ClosedSimilarity.ShapeMoments.mesh_close
#print axioms ClosedSimilarity.ShapeMoments.chart_uniform
