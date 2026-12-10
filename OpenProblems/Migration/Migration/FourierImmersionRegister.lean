import Migration.FourierActiveImmersion

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input
open Flow RestartTube

def SourceArrays.quarterClockOK (a : SourceArrays) : Bool :=
  decide (0<a.rootDen ∧ 4*a.rootDen≤a.rootNum)

theorem SourceArrays.clock_of_check (a : SourceArrays) (ok : a.quarterClockOK=true) :
    0<a.clock ∧ a.clock≤1/4 := by
  obtain ⟨d,b⟩ : 0<a.rootDen ∧ 4*a.rootDen≤a.rootNum := of_decide_eq_true ok
  have p : (0:ℝ)<a.rootNum := by exact_mod_cast (show 0<a.rootNum by omega)
  have d' : (0:ℝ)<a.rootDen := by exact_mod_cast d
  have b' : 4*(a.rootDen:ℝ)≤a.rootNum := by exact_mod_cast b
  unfold SourceArrays.clock
  exact ⟨div_pos d' p,(div_le_iff₀ p).mpr (by linarith only [b'])⟩

/-- Charged estimate on the actual circumference of any admissible comparison immersion. -/
def CertifiedSource.ImmersedCharge (s : CertifiedSource) (q : MixedCertificate.Charges) : Prop :=
  ∀ (t : ℝ) (γ T : ℝ→ℂ) (v w j z d e : ℝ→ℝ) (ρ : ℝ),
    AngularSlice γ T v w ρ → (∀x,HasDerivAt w (j x) x) → Continuous j →
    (∀x∈Set.Icc 0 (2*Real.pi),
      |v x-PhysicalFallbackSix.angularJet s 1 t x|≤1/62500 ∧
      |w x-PhysicalFallbackSix.angularJet s 2 t x|≤1/15625 ∧
      |j x-PhysicalFallbackSix.angularJet s 3 t x|≤4/15625) →
    (∀u,HasDerivAt z (d u) u) → (∀u,HasDerivAt d (e u) u) → Continuous e →
    z (2*Real.pi*ρ)=z 0 → d (2*Real.pi*ρ)=d 0 →
    let a:=ρ*s.arrays.clock
    (∫u in (0:ℝ)..2*Real.pi*ρ,a^4*squareForm 0 (curvature γ (u/ρ))
      (curvatureGradient γ (u/ρ)) (curvatureSecond γ (u/ρ)) (z u) (d u) (e u)+
      (1/40-(q.total:ℝ)/MixedCertificate.scale)*((z u)^2+a^2*(d u)^2))≤
      ∫u in (0:ℝ)..2*Real.pi*ρ,(z u)^2

theorem CertifiedSource.immersed_charge_of_check (s : CertifiedSource) (hr : s.row∈allRows)
    (hz : s.arrays.realZero=true) (hw : ResidualWeights s) (n : ℕ) (q : MixedCertificate.Charges)
    (half : n=2*s.row.source ∨ n=2*s.row.source+1) (data : MixedCertificate.rows[n]?=some (some q))
    (clock : s.arrays.quarterClockOK=true) : s.ImmersedCharge q :=
  s.physical_immersion hr hz hw n q half data (s.arrays.clock_of_check clock)

end MigrationGeometry.NormalJacobi.Rounding.Input
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CertifiedSource.immersed_charge_of_check
