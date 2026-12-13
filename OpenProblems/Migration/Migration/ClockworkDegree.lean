import Migration.FluxFinal

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive
open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric AngleRecovery.Parametric.LocalRate
open ExactInitial ExactInitial.Packed
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- Bound the time exponent of every word, before collecting equal frequencies. -/
private def Low (p : Series) (d : ℕ) : Prop := ∀ z ∈ p, z.1 ≤ d

variable {p q : Series} {d e : ℕ}

private theorem Low.widen (h : Low p d) (le : d ≤ e) : Low p e :=
  fun z hz => (h z hz).trans le

private theorem Low.add (h : Low p d) (k : Low q d) : Low (p ++ q) d := by
  intro z hz
  exact (List.mem_append.mp hz).elim (h z) (k z)

private theorem Low.scaled (h : Low p d) (c : ℂ) : Low (times p c) d := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
  exact h u hu

private theorem Low.sub (h : Low p d) (k : Low q d) : Low (diffS p q) d :=
  h.add (k.scaled (-1))

private theorem Low.mul (h : Low p d) (k : Low q e) : Low (prodS p q) (d+e) := by
  intro z hz
  obtain ⟨u,hu,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
  exact Nat.add_le_add (h u hu) (k v hv)

private theorem Low.square (h : Low p d) : Low (sqS p) (d+d) := h.mul h

private theorem Low.real (h : Low p d) : Low (reS p) d := by
  have k : Low (conjs p) d := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    exact h u hu
  exact (h.add k).scaled _

private theorem Low.space (h : Low p d) : Low (dx p) d := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
  exact h u hu

private theorem Low.time (h : Low p d) : Low (dy p) d := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
  exact (Nat.sub_le u.1 1).trans (h u hu)

private theorem Low.integrate (h : Low p d) : Low (prim p) d := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
  exact h u hu

private theorem layer_zero (d : ℕ) (hi lo : List ExactInitial.Mode) :
    Low (encodeLayers d hi lo) 0 := by
  have zero (rows : List ExactInitial.Mode) : Low (encodeModes rows) 0 := by
    intro z hz
    obtain ⟨m,_,hz⟩ := List.mem_flatMap.mp hz
    have h : Low (encodeMode m) 0 := by
      unfold encodeMode
      split <;> simp [Low, conjs]
    exact h z hz
  exact ((zero hi).add (zero lo)).scaled _

private theorem knot_zero (a : Archive) (j : ℕ) : Low (a.encodedKnot j) 0 := by
  unfold encodedKnot
  split
  · have tab (k : ℤ) (t : Table) : Low (encodeTable k t) 0 := by
      intro z hz
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
      exact le_rfl
    exact ((tab _ _).real.scaled _).add ((tab _ _).real.scaled _)
  split <;> exact layer_zero _ _ _

private theorem cheb_low (j : ℕ) : Low (encodeCheb j) j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [Low, encodeCheb]
  | one => simp [Low, encodeCheb]
  | more n a b =>
    rw [encodeCheb]
    have x : Low [(1,0,2)] 1 := by simp [Low]
    exact ((x.mul b).widen (by omega)).add ((a.scaled _).widen (by omega))

private theorem weight_low (j : ℕ) : Low (encodeWeight j) (j+2) := by
  have h : Low (if j%2 = 0 then encodeCheb 0 else encodeCheb 1) (j+2) := by
    split
    · exact (cheb_low 0).widen (by omega)
    · exact (cheb_low 1).widen (by omega)
  exact (cheb_low (j+2)).add (h.scaled _)

theorem encoded_degree (a : Archive) (j : ℕ) (short : (a.tail j).length ≤ 15) :
    ∀ z ∈ a.encoded j, z.1 ≤ 16 := by
  have w (v : ℂ) : Low [(0,0,1/2),(1,0,v)] 1 := by simp [Low]
  have blend : Low (encodeBlend (a.encodedKnot (j+1)) (a.encodedKnot j)) 1 :=
    ((w _).mul (knot_zero a (j+1))).add ((w _).mul (knot_zero a j))
  have row (i : Fin (a.tail j).length) : Low (a.encodedRow j i) 0 :=
    layer_zero _ _ _
  refine (blend.widen (show 1 ≤ 16 by decide)).add ?_
  intro z hz
  obtain ⟨u,hu,hz⟩ := List.mem_flatten.mp hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
  exact (((weight_low i.val).mul (row i)).widen (show i.val+2+0 ≤ 16 by omega)) z hz

private theorem load_low (S : ℝ) (h : Low p 16) : Low (loadS S p) 80 := by
  have v := h.space.real
  have w := h.space.space.real
  have force : Low (coeffH 1 p) 64 :=
    ((w.square.widen (by decide)).sub (v.square.square.scaled _)).scaled _
  have top := h.space.space.space.space.real
  have cubic := v.square.mul w
  have phase : Low (phaseS p) 80 := (v.mul force.integrate.real).sub
    ((top.widen (by decide)).add ((cubic.scaled _).widen (by decide)))
  exact (phase.scaled _).sub ((h.time.real.scaled _).widen (by decide))

/-- The two endpoint terms are affine, the last tail has degree at most 16,
and the normalized load is at most quintic in the phase. -/
theorem load_degree (a : Archive) (j : ℕ) (short : (a.tail j).length ≤ 15) :
    ∀ z ∈ loadS (LabelRate.h (453-j)) (a.encoded j), z.1 ≤ 80 :=
  load_low _ (a.encoded_degree j short)

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.encoded_degree
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.load_degree
