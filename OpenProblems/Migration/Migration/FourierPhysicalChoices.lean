import Migration.RiccatiRoundingCertificate

namespace MigrationGeometry.NormalJacobi.MixedCertificate

def usesRiccati (n : ℕ) : Bool := (rows[n]?.join).isSome

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem both_halves_agree : (List.range' 46 181).all
    (fun i=>usesRiccati (2*i)==usesRiccati (2*i+1))=true := by decide +kernel

theorem fallback_source_indices : (List.range' 46 181).filter
    (fun i=> !(usesRiccati (2*i)))=[219,220,223] := by decide +kernel

theorem active_half_count : (List.range' 92 362).countP usesRiccati=356 := by decide +kernel

end MigrationGeometry.NormalJacobi.MixedCertificate
#print axioms MigrationGeometry.NormalJacobi.MixedCertificate.fallback_source_indices
