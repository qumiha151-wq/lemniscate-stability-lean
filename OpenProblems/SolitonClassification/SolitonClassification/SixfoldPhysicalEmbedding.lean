import SolitonClassification.SixfoldSectorGluing
import SolitonClassification.SixfoldSeamMotion

noncomputable section
open Set Complex SolitonClassification.Rotating
namespace ClosedSimilarity.AxisReturn.Sixfold.Geometry

/-- Injectivity for the actual, unreoriented shooting coordinates on a full
half-open period. The first-half hypotheses are in the numerical drawing frame. -/
theorem physical_period_injective {u : Triple} (root : residual (Real.pi/6) u=0)
    (len : 0<u 2) (startRay : 0<u 0) (endRay : rotatingP (seed u) (u 2)<0)
    (half : InjOn (fun s => (-rotatingY (seed u) s,rotatingX (seed u) s)) (Icc 0 (u 2)))
    (wedge : ∀s∈Ioo 0 (u 2),0<rotatingX (seed u) s ∧
      0<Real.sin (Real.pi/6)*(-rotatingY (seed u) s)-Real.cos (Real.pi/6)*rotatingX (seed u) s) :
    InjOn (fun s => (rotatingX (seed u) s,rotatingY (seed u) s)) (Ico 0 (12*u 2)) := by
  let z := fun s => plotted u (u 2*s)
  have h : InjOn z (Ico 0 12) := by
    apply ClosedSimilarity.SixfoldSector.twelve_arcs
    · intro s
      change plotted u (_*(-s))=_
      rw [mul_neg,plotted_reflect]
    · intro s
      change plotted u (u 2*(s+2))=_
      rw [show u 2*(s+2)=u 2*s+2*u 2 by ring,plotted_step root]
      rfl
    · refine ⟨u 0,startRay,?_⟩
      simp [z,plotted_start,ClosedSimilarity.SixfoldSector.phase]
    · refine ⟨-rotatingP (seed u) (u 2),neg_pos.mpr endRay,?_⟩
      simpa only [z,mul_one,ClosedSimilarity.SixfoldSector.phase] using plotted_end root
    · intro s hs
      have hs' : u 2*s∈Ioo 0 (u 2) := ⟨mul_pos len hs.1,by simpa using mul_lt_mul_of_pos_left hs.2 len⟩
      simpa only [z,plotted_coord] using wedge _ hs'
    · intro s hs t ht e
      have sc {v : ℝ} (hv : v∈Icc (0:ℝ) 1) : u 2*v∈Icc 0 (u 2) :=
        ⟨mul_nonneg len.le hv.1,by simpa using mul_le_mul_of_nonneg_left hv.2 len.le⟩
      have eq := half (sc hs) (sc ht) (Prod.ext
        (by simpa only [z,plotted_coord] using congrArg Complex.re e)
        (by simpa only [z,plotted_coord] using congrArg Complex.im e))
      exact (mul_right_inj' len.ne').mp eq
  intro s hs t ht e
  have unit {r : ℝ} (hr : r∈Ico 0 (12*u 2)) : r/u 2∈Ico 0 12 :=
    ⟨div_nonneg hr.1 len.le,(div_lt_iff₀ len).mpr hr.2⟩
  have lift (s : ℝ) : z (s/u 2)=plotted u s := by
    dsimp only [z]
    rw [mul_comm,div_mul_cancel₀ _ len.ne']
  have a := h (unit hs) (unit ht) (by
    rw [lift,lift,plotted_coord,plotted_coord]
    exact Complex.ext (congrArg Neg.neg (congrArg Prod.snd e)) (congrArg Prod.fst e))
  exact (div_left_inj' len.ne').mp a

/-- The actual closed arclength parametrization descends to a topological
closed embedding of the parameter circle if it is injective on one period. -/
theorem closed_embedding_of_physical_period {a : State} {L : ℝ}
    (closed : IsClosedRotatingProfile a L)
    (inj : InjOn (fun s => (rotatingX a s,rotatingY a s)) (Ico 0 L)) :
    ∃g : AddCircle L → ℝ×ℝ, Topology.IsClosedEmbedding g ∧
      ∀s : ℝ,g (s:AddCircle L)=(rotatingX a s,rotatingY a s) := by
  let : Fact (0<L):=⟨closed.1⟩
  let f := fun s => (rotatingX a s,rotatingY a s)
  have period : Function.Periodic f L := fun s => Prod.ext (closed.2.2.2.1 s) (closed.2.2.2.2.1 s)
  have cf : Continuous f := closed.2.1.continuous.prodMk closed.2.2.1.continuous
  let g : AddCircle L → ℝ×ℝ := period.lift
  have coe (s : ℝ) : g (s:AddCircle L)=f s := period.lift_coe s
  have eq : g=AddCircle.liftIco L 0 f := by
    funext v
    let w:=AddCircle.equivIco L 0 v
    have hw : (w.val:AddCircle L)=v := AddCircle.coe_equivIco
    rw [←hw,coe,AddCircle.liftIco_coe_apply w.property]
  have cg : Continuous g := by
    rw [eq]
    exact AddCircle.liftIco_zero_continuous (by simpa using (period 0).symm) cf.continuousOn
  refine ⟨g,cg.isClosedEmbedding ?_,coe⟩
  intro v w e
  let i:=AddCircle.equivIco L 0 v
  let j:=AddCircle.equivIco L 0 w
  have hi : (i.val:AddCircle L)=v := AddCircle.coe_equivIco
  have hj : (j.val:AddCircle L)=w := AddCircle.coe_equivIco
  rw [←hi,←hj,coe,coe] at e
  rw [←hi,←hj,inj (by simpa using i.property) (by simpa using j.property) e]

end ClosedSimilarity.AxisReturn.Sixfold.Geometry
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Geometry.physical_period_injective
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Geometry.closed_embedding_of_physical_period
