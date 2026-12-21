import Migration.Carrier.LawDifference

/-! # Lift the quotient to a smooth family of continuous linear maps in all directions -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e x : E → ℝ} {K : Set E}
variable {f g : E → Fields}

theorem Expands.affine (h : Expands e K f g) {S : Set (E × Fields)}
    (m : ∀ p ∈ S, p.1 ∈ K) :
    Expands (fun p => e p.1) S (fun p => f p.1 + p.2) (fun p => g p.1 + p.2) := by
  obtain ⟨r,b⟩ := h
  refine ⟨fun p => r p.1,?_⟩
  intro p hp
  obtain ⟨a,i,j,l⟩ := b p.1 (m p hp)
  have s : ContDiffAt ℝ ∞ Prod.fst p := contDiffAt_fst
  refine ⟨?_,(i.comp p s).add contDiffAt_snd,(j.comp p s).add contDiffAt_snd,l.comp p s⟩
  dsimp only
  rw [a,add_right_comm]

theorem Expands.jac (h : Expands e K f g) (d : ∀ p ∈ K, ContDiffAt ℝ ∞ x p)
    (u : ∀ p ∈ K, (f p).1 ≠ 0) (v : ∀ p ∈ K, (g p).1 ≠ 0) :
    Expands e K (fun p => Modulation.jac (x p) (f p)) (fun p => Modulation.jac (x p) (g p)) := by
  let S := {p : E × Fields | p.1 ∈ K ∧ (f p.1 + p.2).1 ≠ 0 ∧ (g p.1 + p.2).1 ≠ 0}
  have l := (h.affine (S := S) fun _ hp => hp.1).law (x := fun p : E × Fields => x p.1)
    (fun p hp => (d _ hp.1).comp p contDiffAt_fst) (fun _ hp => hp.2.1) (fun _ hp => hp.2.2)
  have a : ∀ p ∈ K, ∀ᶠ q in 𝓝 (0:Fields), (p,q) ∈ S := by
    intro p hp
    have m (z : Fields) (b : z.1 ≠ 0) :
        ∀ᶠ q in 𝓝 (0:Fields), (z+q).1 ≠ 0 :=
      (continuousAt_const.add continuousAt_id).fst.eventually_ne (by simpa using b)
    filter_upwards [m _ (u p hp),m _ (v p hp)] with q j k
    exact ⟨hp,j,k⟩
  obtain ⟨r,w⟩ := Expands.derivative (f := fun p q => Modulation.law (x p) (f p+q))
    (g := fun p q => Modulation.law (x p) (g p+q)) (e := e) l a
  refine ⟨r,?_⟩
  intro p hp
  obtain ⟨_,n⟩ := h
  obtain ⟨_,j,k,_⟩ := n p hp
  have m := (w p hp).1
  dsimp only at m
  rw [translated_d (u p hp),translated_d (v p hp)] at m
  have df := (jac_smooth (p := (x p,f p)) (u p hp)).comp (f := fun y => (x y, f y)) p
    ((d p hp).prodMk j)
  have dg := (jac_smooth (p := (x p,g p)) (v p hp)).comp (f := fun y => (x y, g y)) p
    ((d p hp).prodMk k)
  exact ⟨m,df,dg,(w p hp).2.2.2⟩

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Expands.affine
#print axioms MigrationGeometry.Carrier.Modulation.Expands.jac
