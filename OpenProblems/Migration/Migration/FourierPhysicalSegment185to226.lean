import Migration.FourierAllChargedProfiles
import Migration.FourierVerified220to226
import Migration.FourierImmersionRegister
import Migration.FourierPhysicalSegment197to226
import Migration.FourierSharedMatrix185
import Migration.FourierSharedMatrix186
import Migration.FourierSharedMatrix187
import Migration.FourierSharedMatrix188
import Migration.FourierSharedMatrix189
import Migration.FourierSharedMatrix190
import Migration.FourierSharedMatrix191
import Migration.FourierSharedMatrix192
import Migration.FourierSharedMatrix193
import Migration.FourierSharedMatrix194
import Migration.FourierSharedMatrix195
import Migration.FourierSharedMatrix196

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Segment185to226
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Entry := Segment197to226.Entry

def row185 : Entry := ⟨Shared185.source,
  List.mem_of_getElem? (show allRows[139]?=some Shared185.source.row by rfl),Shared185.zero_modes,Shared185.weights⟩

def row186 : Entry := ⟨Shared186.source,
  List.mem_of_getElem? (show allRows[140]?=some Shared186.source.row by rfl),Shared186.zero_modes,Shared186.weights⟩

def row187 : Entry := ⟨Shared187.source,
  List.mem_of_getElem? (show allRows[141]?=some Shared187.source.row by rfl),Shared187.zero_modes,Shared187.weights⟩

def row188 : Entry := ⟨Shared188.source,
  List.mem_of_getElem? (show allRows[142]?=some Shared188.source.row by rfl),Shared188.zero_modes,Shared188.weights⟩

def row189 : Entry := ⟨Shared189.source,
  List.mem_of_getElem? (show allRows[143]?=some Shared189.source.row by rfl),Shared189.zero_modes,Shared189.weights⟩

def row190 : Entry := ⟨Shared190.source,
  List.mem_of_getElem? (show allRows[144]?=some Shared190.source.row by rfl),Shared190.zero_modes,Shared190.weights⟩

def row191 : Entry := ⟨Shared191.source,
  List.mem_of_getElem? (show allRows[145]?=some Shared191.source.row by rfl),Shared191.zero_modes,Shared191.weights⟩

def row192 : Entry := ⟨Shared192.source,
  List.mem_of_getElem? (show allRows[146]?=some Shared192.source.row by rfl),Shared192.zero_modes,Shared192.weights⟩

def row193 : Entry := ⟨Shared193.source,
  List.mem_of_getElem? (show allRows[147]?=some Shared193.source.row by rfl),Shared193.zero_modes,Shared193.weights⟩

def row194 : Entry := ⟨Shared194.source,
  List.mem_of_getElem? (show allRows[148]?=some Shared194.source.row by rfl),Shared194.zero_modes,Shared194.weights⟩

def row195 : Entry := ⟨Shared195.source,
  List.mem_of_getElem? (show allRows[149]?=some Shared195.source.row by rfl),Shared195.zero_modes,Shared195.weights⟩

def row196 : Entry := ⟨Shared196.source,
  List.mem_of_getElem? (show allRows[150]?=some Shared196.source.row by rfl),Shared196.zero_modes,Shared196.weights⟩

def entries : List Entry := [row185,row186,row187,row188,row189,row190,row191,row192,row193,row194,row195,row196] ++ Segment197to226.entries

theorem indices : entries.map (fun p=>p.source.row.source)=List.range' 185 42 := by rfl

theorem covers (n : ℕ) (hlo : 370≤n) (hhi : n<454) :
    ∃ p∈entries, n=2*p.source.row.source ∨ n=2*p.source.row.source+1 := by
  have mem : n/2∈List.range' 185 42 := List.mem_range'.mpr ⟨n/2-185,by omega,by omega⟩
  rw [←indices] at mem
  obtain ⟨p,hp,he⟩:=List.mem_map.mp mem
  exact ⟨p,hp,by change p.source.row.source=n/2 at he;omega⟩

/-- Every active subdivision of the registered segment has a checked source and its own charged integral bound. -/
theorem active_half (n : ℕ) (lo : 370≤n) (hi : n<454) (q : MixedCertificate.Charges)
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

theorem active_immersion (n : ℕ) (lo : 370≤n) (hi : n<454) (q : MixedCertificate.Charges)
    (data : MixedCertificate.rows[n]?=some (some q)) :
    ∃ p∈entries, (n=2*p.source.row.source ∨ n=2*p.source.row.source+1) ∧ p.source.ImmersedCharge q := by
  obtain ⟨p,hp,h⟩:=covers n lo hi
  exact ⟨p,hp,h,p.source.immersed_charge_of_check p.registered p.zero_modes p.weights n q h data
    (List.all_eq_true.mp checked_clocks p hp)⟩

end MigrationGeometry.NormalJacobi.Rounding.Input.Segment185to226
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Segment185to226.active_half
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Segment185to226.active_immersion
