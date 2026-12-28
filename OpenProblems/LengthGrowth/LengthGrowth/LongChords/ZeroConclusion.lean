import LengthGrowth.LongChords.ZeroUncapped

/-! # The phase inequality through zero stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace LengthGrowth.LongChords.Recovery.Material.Zero

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}


variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c}
open Oscillation Oscillation.Rotor

/-- Conclusions in the original bending clock. The positions, their spatial BV bounds,
and the uniform convergence of the physical clocks and energies are in 'limit'.
'Trace.uniform' and 'Trace.ct' give the two assertions of convergence in C(L¹). -/
structure ThroughZeros (z₁ : Cohort ps c) (τ μ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) : Prop where
  limit : Limit z₁ τ μ Y₁ Y₂
  small : SmallStress τ μ Y₁ Y₂
  area : ∀ s∈unitSeg,phaseAt μ Y₁ Y₂ s≤√(μ s*total
    (Planar.rad (deriv (canon Y₁ s)) (deriv (canon Y₂ s))))
  decreases : AntitoneOn (phaseAt μ Y₁ Y₂) unitSeg
  inverse : ∀ᵐ s ∂clockVol,0<deriv τ s →
    phaseAt μ Y₁ Y₂ s=μ s*total
      (fun x => (amplitude (fieldX μ Y₁ Y₂ s) (fieldY μ Y₁ Y₂ s) x)⁻¹)
  moving : ∀ (ι : ℕ → ℕ) (_ : Tendsto ι atTop atTop) (σ : ℕ → ℝ) (s D : ℝ),
    s∈unitSeg → (∀ n,σ n∈unitSeg) → Tendsto σ atTop (𝓝 s) →
    (∀ n,(ps (ι n)).loss ((ps (ι n)).phys (σ n))≤D) →
    Tendsto (fun n => mean*actual (ps (ι n)) (σ n)) atTop (𝓝 (phaseAt μ Y₁ Y₂ s))
  quantitative : ∀ k : ℝ,0<k → ∀ t s,Cap.Strip t s →
    Integrable (Cap.dropAt k τ μ Y₁ Y₂) clockVol ∧
      Cap.capped k μ Y₁ Y₂ s+(∫ x in t..s,Cap.dropAt k τ μ Y₁ Y₂ x)≤Cap.capped k μ Y₁ Y₂ t
  strict : ∀ k : ℝ,0<k → ∀ t s,Cap.Strip t s → τ t<τ s →
    Cap.capped k μ Y₁ Y₂ s<Cap.capped k μ Y₁ Y₂ t

/-- The weaker sufficient condition (9) on the recovered stress. -/
theorem Limit.through_zeros (v : Limit z₁ τ μ Y₁ Y₂) (j : SmallStress τ μ Y₁ Y₂) :
    ThroughZeros z₁ τ μ Y₁ Y₂ := by
  refine ⟨v,j,fun s o => Cap.phase_bound (v.pos o) (v.fst.canon.bv s o) (v.snd.canon.bv s o),
    Cap.phase_all_times v j,v.phase_ae,?_,fun _ l _ _ o => Cap.quantitative l v j o,
    fun _ l _ _ o => Cap.strict_capped l v j o⟩
  intro ι h σ s D a b u y
  exact (show Visit (z₁.sub h) τ μ Y₁ Y₂ σ s D from ⟨v.sub h,a,b,u,y⟩).phase

/-- The phase theorem under (1) and the regularized loss bound (2).
There is no lower bound on the stress and no cap-dependent extraction. -/
theorem phase_through_zeros (a : ∀ n,SmoothStart (ps n)) (b : ∀ n,Adequate (ps n) c)
    (h : Tendsto k₁ atTop atTop) (j : SmallLoss ps) :
    ∃ ι : ℕ → ℕ,StrictMono ι ∧
      ∃ z : Cohort (k₁:=k₁ ∘ ι) (fun n => ps (ι n)) c,
      ∃ τ μ Y₁ Y₂,ThroughZeros z τ μ Y₁ Y₂ := by
  obtain ⟨u,r,w⟩ := prepare a b h
  obtain ⟨i,k,τ,μ,Y₁,Y₂,v⟩ := w.compact
  exact ⟨u ∘ i,r.comp k,w.sub k.tendsto_atTop,τ,μ,Y₁,Y₂,
    v.through_zeros (v.small_stress ((j.sub u).sub i))⟩

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Limit.through_zeros
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.phase_through_zeros
