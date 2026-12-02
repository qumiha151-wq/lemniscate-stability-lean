import SolitonClassification.SixfoldRootEmbedding

noncomputable section
open Set SolitonClassification.Rotating SolitonClassification.Rotating.NormalEvolution
namespace ClosedSimilarity.AxisReturn.Sixfold.Geometry

/-- At every physical time the positive dilation and the transported material
parameter give a closed embedding and precisely the dilated initial image. -/
theorem homothetic_embedding_at_time {a : State} {L : ℝ}
    (closed : IsClosedRotatingProfile a L) (noSpin : a 4=0)
    {g : AddCircle L → ℝ×ℝ} (embed : Topology.IsClosedEmbedding g)
    (initial : ∀s : ℝ,g (s:AddCircle L)=(rotatingX a s,rotatingY a s)) (t : ℝ) :
    ∃G : AddCircle L → ℝ×ℝ, Topology.IsClosedEmbedding G ∧
      (∀s : ℝ,G (s:AddCircle L)=(normalX a L closed t s,normalY a L closed t s)) ∧
      range G=(fun p : ℝ×ℝ => (dilationScale t*p.1,dilationScale t*p.2)) '' range g := by
  let : Fact (0<L):=⟨closed.1⟩
  let f:=rotatingReparamField a L closed
  have per (u : ℝ) : Function.Periodic (fun s => (scalarFlow f u s:AddCircle L)) L := by
    intro s
    change (scalarFlow f u (s+f.period):AddCircle L)=(scalarFlow f u s:AddCircle L)
    rw [scalarFlow_period_add,show f.period=L by rfl,AddCircle.coe_add_period]
  let q (u : ℝ) : AddCircle L → AddCircle L := (per u).lift
  have qreal (u s : ℝ) : q u (s:AddCircle L)=(scalarFlow f u s:AddCircle L) := (per u).lift_coe s
  have qc (u : ℝ) : Continuous (q u) := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact (AddCircle.continuous_mk' L).comp (scalarFlow_space_continuous f u)
  have allReal (v : AddCircle L) : ∃s : ℝ,(s:AddCircle L)=v :=
    ⟨(AddCircle.equivIco L 0 v).val,AddCircle.coe_equivIco⟩
  have inv (u : ℝ) (v : AddCircle L) : q (-u) (q u v)=v := by
    obtain ⟨s,rfl⟩:=allReal v
    rw [qreal,qreal,scalarFlow_inverse]
  let τ:=logClock t
  let scale (p : ℝ×ℝ) := (dilationScale t*p.1,dilationScale t*p.2)
  let G:=scale ∘ g ∘ q τ
  have sc : Continuous scale := (continuous_const.mul continuous_fst).prodMk
    (continuous_const.mul continuous_snd)
  have Gi : Function.Injective G := by
    intro v w e
    have D:= (dilationScale_pos t).ne'
    have same : g (q τ v)=g (q τ w) := Prod.ext
      ((mul_right_inj' D).mp (congrArg Prod.fst e)) ((mul_right_inj' D).mp (congrArg Prod.snd e))
    have qeq:=embed.injective same
    rw [←inv τ v,←inv τ w,qeq]
  refine ⟨G,(sc.comp (embed.continuous.comp (qc τ))).isClosedEmbedding Gi,?_,?_⟩
  · intro s
    change scale (g (q τ (s:AddCircle L)))=_
    rw [qreal,initial]
    simp [scale,normalX,normalY,normalLogX,normalLogY,noSpin,dilationScale,normalParameter,f,τ]
  · ext p
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨g (q τ v),⟨q τ v,rfl⟩,rfl⟩
    · rintro ⟨_,⟨v,rfl⟩,rfl⟩
      refine ⟨q (-τ) v,?_⟩
      change scale (g (q τ (q (-τ) v)))=scale (g v)
      rw [show q τ (q (-τ) v)=v by simpa only [neg_neg] using inv (-τ) v]

end ClosedSimilarity.AxisReturn.Sixfold.Geometry
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Geometry.homothetic_embedding_at_time
