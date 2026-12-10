import Migration.FourierLaunchRadix

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch
open MigrationGeometry.RestartDuhamel.ExactInitial

def modeList (v : List Raw) : List JetMode := v.map fun a=>(a.space,a.re,a.im)
def jets : ℕ→List JetMode→List JetMode
  | 0,l=>l
  | n+1,l=>(jets n l).map diffMode
def jetMass (n : ℕ) (l : List JetMode) := totalAmplitude (jets n l)

theorem jets_append (n : ℕ) (l r : List JetMode) : jets n (l++r)=jets n l++jets n r := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [jets,ih,List.map_append]

theorem jet_join {n : ℕ} {l r : List JetMode} {x y : ℤ}
    (hl : jetMass n l=x) (hr : jetMass n r=y) : jetMass n (l++r)=x+y := by
  simpa only [jetMass,jets_append,totalAmplitude,List.map_append,List.sum_append] using
    congrArg₂ (fun a b:ℤ=>a+b) hl hr

theorem scaled_stat_join {w : ℕ} {s : Bool} {z : ℤ} {x y : List JetMode} {u v : MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Stats}
    (hx : stats w s (scaled z x)=u) (hy : stats w s (scaled z y)=v) :
    stats w s (scaled z (x++y))=u.add v := by
  rw [show scaled z (x++y)=scaled z x++scaled z y from List.map_append]
  exact stat_join hx hy

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.jet_join
