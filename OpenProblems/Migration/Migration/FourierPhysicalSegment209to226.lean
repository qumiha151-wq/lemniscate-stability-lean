import Migration.FourierAllChargedProfiles
import Migration.FourierVerified220to226
import Migration.FourierSharedMatrix209
import Migration.FourierSharedMatrix210
import Migration.FourierSharedMatrix211
import Migration.FourierSharedMatrix212
import Migration.FourierSharedMatrix213
import Migration.FourierSharedMatrix214
import Migration.FourierSpectrum215
import Migration.FourierSpectrum216
import Migration.FourierSpectrum217
import Migration.FourierSpectrum218
import Migration.FourierSharedMatrix219

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Segment209to226
set_option maxRecDepth 100000
set_option maxHeartbeats 0

structure Entry where
  source : CertifiedSource
  registered : source.row∈allRows
  zero_modes : source.arrays.realZero=true
  weights : ResidualWeights source

def row209 : Entry := ⟨Shared209.source,
  List.mem_of_getElem? (show allRows[163]?=some Shared209.source.row by rfl),Shared209.zero_modes,Shared209.weights⟩

def row210 : Entry := ⟨Shared210.source,
  List.mem_of_getElem? (show allRows[164]?=some Shared210.source.row by rfl),Shared210.zero_modes,Shared210.weights⟩

def row211 : Entry := ⟨Shared211.source,
  List.mem_of_getElem? (show allRows[165]?=some Shared211.source.row by rfl),Shared211.zero_modes,Shared211.weights⟩

def row212 : Entry := ⟨Shared212.source,
  List.mem_of_getElem? (show allRows[166]?=some Shared212.source.row by rfl),Shared212.zero_modes,Shared212.weights⟩

def row213 : Entry := ⟨Shared213.source,
  List.mem_of_getElem? (show allRows[167]?=some Shared213.source.row by rfl),Shared213.zero_modes,Shared213.weights⟩

def row214 : Entry := ⟨Shared214.source,
  List.mem_of_getElem? (show allRows[168]?=some Shared214.source.row by rfl),Shared214.zero_modes,Shared214.weights⟩

def row215 : Entry := ⟨SourceBatch200to226.source215,
  List.mem_of_getElem? (show allRows[169]?=some SourceBatch200to226.source215.row by rfl),VerifiedZero.source215,Source215.residual_weights⟩

def row216 : Entry := ⟨SourceBatch200to226.source216,
  List.mem_of_getElem? (show allRows[170]?=some SourceBatch200to226.source216.row by rfl),VerifiedZero.source216,Source216.residual_weights⟩

def row217 : Entry := ⟨SourceBatch200to226.source217,
  List.mem_of_getElem? (show allRows[171]?=some SourceBatch200to226.source217.row by rfl),VerifiedZero.source217,Source217.residual_weights⟩

def row218 : Entry := ⟨SourceBatch200to226.source218,
  List.mem_of_getElem? (show allRows[172]?=some SourceBatch200to226.source218.row by rfl),VerifiedZero.source218,Source218.residual_weights⟩

def row219 : Entry := ⟨Shared219.source,
  List.mem_of_getElem? (show allRows[173]?=some Shared219.source.row by rfl),Shared219.zero_modes,Shared219.weights⟩

def row220 : Entry := ⟨SourceBatch200to226.source220,
  List.mem_of_getElem? (show allRows[174]?=some SourceBatch200to226.source220.row by rfl),VerifiedZero.source220,(Verified220to226.weights _ (by rw [Verified220to226.verified_list];simp))⟩

def row221 : Entry := ⟨SourceBatch200to226.source221,
  List.mem_of_getElem? (show allRows[175]?=some SourceBatch200to226.source221.row by rfl),VerifiedZero.source221,(Verified220to226.weights _ (by rw [Verified220to226.verified_list];simp))⟩

def row222 : Entry := ⟨SourceBatch200to226.source222,
  List.mem_of_getElem? (show allRows[176]?=some SourceBatch200to226.source222.row by rfl),VerifiedZero.source222,(Verified220to226.weights _ (by rw [Verified220to226.verified_list];simp))⟩

def row223 : Entry := ⟨SourceBatch200to226.source223,
  List.mem_of_getElem? (show allRows[177]?=some SourceBatch200to226.source223.row by rfl),VerifiedZero.source223,(Verified220to226.weights _ (by rw [Verified220to226.verified_list];simp))⟩

def row224 : Entry := ⟨SourceBatch200to226.source224,
  List.mem_of_getElem? (show allRows[178]?=some SourceBatch200to226.source224.row by rfl),VerifiedZero.source224,(Verified220to226.weights _ (by rw [Verified220to226.verified_list];simp))⟩

def row225 : Entry := ⟨SourceBatch200to226.source225,
  List.mem_of_getElem? (show allRows[179]?=some SourceBatch200to226.source225.row by rfl),VerifiedZero.source225,(Verified220to226.weights _ (by rw [Verified220to226.verified_list];simp))⟩

def row226 : Entry := ⟨SourceBatch200to226.source226,
  List.mem_of_getElem? (show allRows[180]?=some SourceBatch200to226.source226.row by rfl),VerifiedZero.source226,(Verified220to226.weights _ (by rw [Verified220to226.verified_list];simp))⟩

def entries : List Entry := [row209,row210,row211,row212,row213,row214,row215,row216,row217,row218,row219,row220,row221,row222,row223,row224,row225,row226]

theorem indices : entries.map (fun p=>p.source.row.source)=List.range' 209 18 := by rfl

theorem covers (n : ℕ) (hlo : 418≤n) (hhi : n<454) :
    ∃ p∈entries, n=2*p.source.row.source ∨ n=2*p.source.row.source+1 := by
  have mem : n/2∈List.range' 209 18 := List.mem_range'.mpr ⟨n/2-209,by omega,by omega⟩
  rw [←indices] at mem
  obtain ⟨p,hp,he⟩:=List.mem_map.mp mem
  exact ⟨p,hp,by change p.source.row.source=n/2 at he;omega⟩

/-- Every active subdivision of the registered segment has a checked source and its own charged integral bound. -/
theorem active_half (n : ℕ) (lo : 418≤n) (hi : n<454) (q : MixedCertificate.Charges)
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

end MigrationGeometry.NormalJacobi.Rounding.Input.Segment209to226
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Segment209to226.active_half
