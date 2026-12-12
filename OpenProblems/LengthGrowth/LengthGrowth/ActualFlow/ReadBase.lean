import LengthGrowth.ActualFlow.ReadPair

/-! Recover spatial representatives from the trace with values in L².
Both pairs of boundary conditions are imposed by the same construction. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector


def ReadsOn (L : ℝ) (u : ℝ → ℝ) (f : H) : Prop :=
  ∀ᵐ x ∂endMeasure L, u x = (f x).re

structure ReadTrace (L : ℝ) (U : Fin 3 → H) : Prop where
  value : ReadsOn L (readValue L (U 2)) (U 0)
  slope : ReadsOn L (readSlope L (U 2)) (U 1)

variable {a : Profile} {R η C K ρ : ℝ} {k w v : ℝ → ℝ}

theorem Spatial.read {L : ℝ → ℝ} {Y : Fin 5 → Forcing} (h : Spatial L Y)
    {U : ℝ → Fin 3 → H}
    (ht : ∀ᵐ t ∂half, ∀ i : Fin 3, U t i = Y (Fin.castLE (by decide : 3 ≤ 5) i) t) :
    ∀ᵐ t ∂half, ReadTrace (L t) (U t) ∧
      ReadsOn (L t) (readValue (L t) (Y 4 t)) (U t 2) ∧
      ReadsOn (L t) (readSlope (L t) (Y 4 t)) (Y 3 t) := by
  filter_upwards [h,ht] with t he hu
  obtain ⟨p,_,_,hp,hs,h₀,h₂,h₁,h₃⟩ := he
  have h0 : U t 0 = Y 0 t := hu 0
  have h1 : U t 1 = Y 1 t := hu 1
  have h2 : U t 2 = Y 2 t := hu 2
  have hq := read_pair (p := p 0) (q := p 1) (r := p 2)
    (hs 0) (hs 1) h₀ h₁ (f := U t 2) (hp.mono fun x h => (h 2).trans (congrArg (fun F : H => F x) h2.symm))
  have hr := read_pair (p := p 2) (q := p 3) (r := p 4)
    (hs 2) (hs 3) h₂ h₃ (f := Y 4 t) (hp.mono fun _ h => h 4)
  have hm : ∀ᵐ x ∂endMeasure (L t), x ∈ Icc 0 (L t) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hx => Ioc_subset_Icc_self hx
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · filter_upwards [hp,hm] with x hx hi
    rw [(hq x hi).1,hx 0,h0]
  · filter_upwards [hp,hm] with x hx hi
    rw [(hq x hi).2,hx 1,h1]
  · filter_upwards [hp,hm] with x hx hi
    rw [(hr x hi).1,hx 2,h2]
  · filter_upwards [hp,hm] with x hx hi
    rw [(hr x hi).2,hx 3]

theorem Response.read_ae (P : Response a R η C K ρ k w v) (g : Forcing) :
    ∀ᵐ t ∂half, ReadTrace (lengthAt R a.w t) (P.U g t) :=
  ((P.regular g).1.spatial.read (P.regular g).2.2).mono fun _ ht => ht.1

theorem Response.second_cont (P : Response a R η C K ρ k w v) (g : Forcing) :
    Continuous (fun t => P.U g t 2) :=
  continuous_pi_iff.mp (P.regular g).2.1 2


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.Spatial.read
#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.read_ae
