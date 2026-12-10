import Migration.FourierAllChargedProfiles
import Migration.FourierVerified220to226
import Migration.FourierImmersionRegister
import Migration.FourierPhysicalSegment185to226
import Migration.FourierSharedMatrix178
import Migration.FourierSharedMatrix179
import Migration.FourierSharedMatrix180
import Migration.FourierSharedMatrix181
import Migration.FourierSharedMatrix182
import Migration.FourierSharedMatrix183
import Migration.FourierSharedMatrix184

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Segment178to226
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Entry := Segment185to226.Entry

def row178 : Entry := ⟨Shared178.source,
  List.mem_of_getElem? (show allRows[132]?=some Shared178.source.row by rfl),Shared178.zero_modes,Shared178.weights⟩

def row179 : Entry := ⟨Shared179.source,
  List.mem_of_getElem? (show allRows[133]?=some Shared179.source.row by rfl),Shared179.zero_modes,Shared179.weights⟩

def row180 : Entry := ⟨Shared180.source,
  List.mem_of_getElem? (show allRows[134]?=some Shared180.source.row by rfl),Shared180.zero_modes,Shared180.weights⟩

def row181 : Entry := ⟨Shared181.source,
  List.mem_of_getElem? (show allRows[135]?=some Shared181.source.row by rfl),Shared181.zero_modes,Shared181.weights⟩

def row182 : Entry := ⟨Shared182.source,
  List.mem_of_getElem? (show allRows[136]?=some Shared182.source.row by rfl),Shared182.zero_modes,Shared182.weights⟩

def row183 : Entry := ⟨Shared183.source,
  List.mem_of_getElem? (show allRows[137]?=some Shared183.source.row by rfl),Shared183.zero_modes,Shared183.weights⟩

def row184 : Entry := ⟨Shared184.source,
  List.mem_of_getElem? (show allRows[138]?=some Shared184.source.row by rfl),Shared184.zero_modes,Shared184.weights⟩

def entries : List Entry := [row178,row179,row180,row181,row182,row183,row184] ++ Segment185to226.entries

theorem indices : entries.map (fun p=>p.source.row.source)=List.range' 178 49 := by rfl

theorem covers (n : ℕ) (hlo : 356≤n) (hhi : n<454) :
    ∃ p∈entries, n=2*p.source.row.source ∨ n=2*p.source.row.source+1 := by
  have mem : n/2∈List.range' 178 49 := List.mem_range'.mpr ⟨n/2-178,by omega,by omega⟩
  rw [←indices] at mem
  obtain ⟨p,hp,he⟩:=List.mem_map.mp mem
  exact ⟨p,hp,by change p.source.row.source=n/2 at he;omega⟩

/-- Every active subdivision of the registered segment has a checked source and its own charged integral bound. -/
theorem active_half (n : ℕ) (lo : 356≤n) (hi : n<454) (q : MixedCertificate.Charges)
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

theorem active_immersion (n : ℕ) (lo : 356≤n) (hi : n<454) (q : MixedCertificate.Charges)
    (data : MixedCertificate.rows[n]?=some (some q)) :
    ∃ p∈entries, (n=2*p.source.row.source ∨ n=2*p.source.row.source+1) ∧ p.source.ImmersedCharge q := by
  obtain ⟨p,hp,h⟩:=covers n lo hi
  exact ⟨p,hp,h,p.source.immersed_charge_of_check p.registered p.zero_modes p.weights n q h data
    (List.all_eq_true.mp checked_clocks p hp)⟩

end MigrationGeometry.NormalJacobi.Rounding.Input.Segment178to226
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Segment178to226.active_half
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Segment178to226.active_immersion
