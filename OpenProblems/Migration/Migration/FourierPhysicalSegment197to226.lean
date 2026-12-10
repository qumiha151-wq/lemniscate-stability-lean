import Migration.FourierAllChargedProfiles
import Migration.FourierVerified220to226
import Migration.FourierPhysicalSegment209to226
import Migration.FourierSharedMatrix197
import Migration.FourierSharedMatrix198
import Migration.FourierSharedMatrix199
import Migration.FourierSharedMatrix200
import Migration.FourierSharedMatrix201
import Migration.FourierSharedMatrix202
import Migration.FourierSharedMatrix203
import Migration.FourierSharedMatrix204
import Migration.FourierSharedMatrix205
import Migration.FourierSharedMatrix206
import Migration.FourierSharedMatrix207
import Migration.FourierSharedMatrix208

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Segment197to226
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Entry := Segment209to226.Entry

def row197 : Entry := ⟨Shared197.source,
  List.mem_of_getElem? (show allRows[151]?=some Shared197.source.row by rfl),Shared197.zero_modes,Shared197.weights⟩

def row198 : Entry := ⟨Shared198.source,
  List.mem_of_getElem? (show allRows[152]?=some Shared198.source.row by rfl),Shared198.zero_modes,Shared198.weights⟩

def row199 : Entry := ⟨Shared199.source,
  List.mem_of_getElem? (show allRows[153]?=some Shared199.source.row by rfl),Shared199.zero_modes,Shared199.weights⟩

def row200 : Entry := ⟨Shared200.source,
  List.mem_of_getElem? (show allRows[154]?=some Shared200.source.row by rfl),Shared200.zero_modes,Shared200.weights⟩

def row201 : Entry := ⟨Shared201.source,
  List.mem_of_getElem? (show allRows[155]?=some Shared201.source.row by rfl),Shared201.zero_modes,Shared201.weights⟩

def row202 : Entry := ⟨Shared202.source,
  List.mem_of_getElem? (show allRows[156]?=some Shared202.source.row by rfl),Shared202.zero_modes,Shared202.weights⟩

def row203 : Entry := ⟨Shared203.source,
  List.mem_of_getElem? (show allRows[157]?=some Shared203.source.row by rfl),Shared203.zero_modes,Shared203.weights⟩

def row204 : Entry := ⟨Shared204.source,
  List.mem_of_getElem? (show allRows[158]?=some Shared204.source.row by rfl),Shared204.zero_modes,Shared204.weights⟩

def row205 : Entry := ⟨Shared205.source,
  List.mem_of_getElem? (show allRows[159]?=some Shared205.source.row by rfl),Shared205.zero_modes,Shared205.weights⟩

def row206 : Entry := ⟨Shared206.source,
  List.mem_of_getElem? (show allRows[160]?=some Shared206.source.row by rfl),Shared206.zero_modes,Shared206.weights⟩

def row207 : Entry := ⟨Shared207.source,
  List.mem_of_getElem? (show allRows[161]?=some Shared207.source.row by rfl),Shared207.zero_modes,Shared207.weights⟩

def row208 : Entry := ⟨Shared208.source,
  List.mem_of_getElem? (show allRows[162]?=some Shared208.source.row by rfl),Shared208.zero_modes,Shared208.weights⟩

def entries : List Entry := [row197,row198,row199,row200,row201,row202,row203,row204,row205,row206,row207,row208] ++ Segment209to226.entries

theorem indices : entries.map (fun p=>p.source.row.source)=List.range' 197 30 := by rfl

theorem covers (n : ℕ) (hlo : 394≤n) (hhi : n<454) :
    ∃ p∈entries, n=2*p.source.row.source ∨ n=2*p.source.row.source+1 := by
  have mem : n/2∈List.range' 197 30 := List.mem_range'.mpr ⟨n/2-197,by omega,by omega⟩
  rw [←indices] at mem
  obtain ⟨p,hp,he⟩:=List.mem_map.mp mem
  exact ⟨p,hp,by change p.source.row.source=n/2 at he;omega⟩

/-- Every active subdivision of the registered segment has a checked source and its own charged integral bound. -/
theorem active_half (n : ℕ) (lo : 394≤n) (hi : n<454) (q : MixedCertificate.Charges)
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

end MigrationGeometry.NormalJacobi.Rounding.Input.Segment197to226
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Segment197to226.active_half
