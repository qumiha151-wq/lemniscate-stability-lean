import Migration.FourierAllChargedProfiles
import Migration.FourierVerified220to226
import Migration.FourierImmersionRegister
import Migration.FourierPhysicalSegment178to226
import Migration.FourierSharedMatrix176
import Migration.FourierSharedMatrix177

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Segment176to226
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Entry := Segment178to226.Entry

def row176 : Entry := ⟨Shared176.source,
  List.mem_of_getElem? (show allRows[130]?=some Shared176.source.row by rfl),Shared176.zero_modes,Shared176.weights⟩

def row177 : Entry := ⟨Shared177.source,
  List.mem_of_getElem? (show allRows[131]?=some Shared177.source.row by rfl),Shared177.zero_modes,Shared177.weights⟩

def entries : List Entry := [row176,row177] ++ Segment178to226.entries

theorem indices : entries.map (fun p=>p.source.row.source)=List.range' 176 51 := by rfl

theorem covers (n : ℕ) (hlo : 352≤n) (hhi : n<454) :
    ∃ p∈entries, n=2*p.source.row.source ∨ n=2*p.source.row.source+1 := by
  have mem : n/2∈List.range' 176 51 := List.mem_range'.mpr ⟨n/2-176,by omega,by omega⟩
  rw [←indices] at mem
  obtain ⟨p,hp,he⟩:=List.mem_map.mp mem
  exact ⟨p,hp,by change p.source.row.source=n/2 at he;omega⟩

/-- Every active subdivision of the registered segment has a checked source and its own charged integral bound. -/
theorem active_half (n : ℕ) (lo : 352≤n) (hi : n<454) (q : MixedCertificate.Charges)
    (data : MixedCertificate.rows[n]?=some (some q)) :
    ∃ p∈entries, (n=2*p.source.row.source ∨ n=2*p.source.row.source+1) ∧
      ∀ (t : ℝ) (K W J z d e : ℝ→ℝ), Continuous K → Continuous W → Continuous J →
      (∀y∈Set.Icc 0 p.source.arrays.period,
        |K y-p.source.arrays.spatial .v t y|≤1/250000 ∧ |W y-p.source.arrays.spatial .w t y|≤1/250000 ∧
        |J y-p.source.arrays.spatial .j t y|≤1/250000) →
      (∀y,HasDerivAt z (d y) y) → (∀y,HasDerivAt d (e y) y) → Continuous e →
      z p.source.arrays.period=z 0 → d p.source.arrays.period=d 0 →
      (∫y in (0:ℝ)..p.source.arrays.period,squareForm 0 (K y) (W y) (J y) (z y) (d y) (e y)+
        (1/40-(q.total:ℝ)/MixedCertificate.scale)*((z y)^2+(d y)^2))≤
        ∫y in (0:ℝ)..p.source.arrays.period,(z y)^2 := by
  obtain ⟨p,hp,h⟩:=covers n lo hi
  exact ⟨p,hp,h,p.source.physical_charged_profile p.registered p.zero_modes p.weights n q h data⟩

theorem checked_clocks : entries.all (fun p=>p.source.arrays.quarterClockOK)=true := by decide +kernel

theorem active_immersion (n : ℕ) (lo : 352≤n) (hi : n<454) (q : MixedCertificate.Charges)
    (data : MixedCertificate.rows[n]?=some (some q)) :
    ∃ p∈entries, (n=2*p.source.row.source ∨ n=2*p.source.row.source+1) ∧ p.source.ImmersedCharge q := by
  obtain ⟨p,hp,h⟩:=covers n lo hi
  exact ⟨p,hp,h,p.source.immersed_charge_of_check p.registered p.zero_modes p.weights n q h data
    (List.all_eq_true.mp checked_clocks p hp)⟩

end MigrationGeometry.NormalJacobi.Rounding.Input.Segment176to226
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Segment176to226.active_half
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Segment176to226.active_immersion
