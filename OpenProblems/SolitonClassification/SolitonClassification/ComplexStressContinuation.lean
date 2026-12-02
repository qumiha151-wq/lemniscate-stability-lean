import SolitonClassification.ComplexStressDiskGluing
import SolitonClassification.ComplexStressRadiusBounds

noncomputable section
open Complex Metric Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
namespace ClosedSimilarity.ComplexStress

/-- A common holomorphic existence radius on each bounded set of states. -/
def UniformLocalExistence (a b : ℂ) : Prop :=
  ∀B : ℝ,0≤B → ∃d : ℝ,0<d ∧ ∀(x : ℂ) (u : State),‖u‖≤B →
    ∃Y : ℂ→State,Y x=u ∧ Solves a b Y (ball x d)

def DiskAvailable (a b : ℂ) (u : State) (r : ℝ) : Prop :=
  ∃Y : ℂ→State,Y 0=u ∧ Solves a b Y (ball 0 r)

theorem arbitrary_disk_of_curvature_bound {a b : ℂ} {u : State} (localEx : UniformLocalExistence a b)
    (bound : ∀R : ℝ,0<R → ∃M : ℝ,∀r : ℝ,0<r → r≤R →
      ∀Y : ℂ→State,Y 0=u → Solves a b Y (ball 0 r) → ∀z∈ball (0:ℂ) r,‖Y z 0‖≤M)
    {R : ℝ} (Rp : 0<R) : DiskAvailable a b u R := by
  obtain ⟨d₀,d₀p,initial⟩:=localEx ‖u‖ (norm_nonneg _)
  have exists0 : DiskAvailable a b u d₀ := initial 0 u le_rfl
  obtain ⟨M,cap⟩:=bound R Rp
  let B:=max 0 (gronwallBound ‖u‖ (R*(1+M)) (R*(M^3+‖a‖+‖b‖)) 1)
  obtain ⟨d,dp,charts⟩:=localEx B (le_max_left ..)
  by_contra no
  have strict {r : ℝ} (ok : DiskAvailable a b u r) : r<R := by
    by_contra! ge
    obtain ⟨Y,hi,sy⟩:=ok
    exact no ⟨Y,hi,sy.mono (ball_subset_ball ge)⟩
  have step {r : ℝ} (rp : 0<r) (ok : DiskAvailable a b u r) : DiskAvailable a b u (r+d) := by
    have rr:=(strict ok).le
    obtain ⟨Y,y0,sy⟩:=ok
    have point (x : ℂ) (hx : x∈ball (0:ℂ) r) : ‖Y x‖≤B := by
      have est:=radial_state_bound rr sy.derivative (cap r rp rr Y y0 sy) hx
      rw [y0] at est
      exact est.trans (le_max_right ..)
    obtain ⟨Z,sz,ag⟩:=disk_enlargement rp dp sy (fun x hx=>by
      obtain ⟨g,eq,sg⟩:=charts x (Y x) (point x hx)
      exact ⟨g,sg,eq⟩)
    exact ⟨Z,(ag (mem_ball_self rp)).trans y0,sz⟩
  have iter (n : ℕ) : DiskAvailable a b u (d₀+n*d) := by
    induction n with
    | zero => simpa using exists0
    | succ n ih => simpa only [Nat.cast_succ,add_mul,one_mul,←add_assoc] using step (by positivity) ih
  obtain ⟨n,hn⟩:=exists_nat_gt ((R-d₀)/d)
  have h:=strict (iter n)
  have hh:=(div_lt_iff₀ dp).mp hn
  linarith

/-- Finite-radius bounds on curvature alone give a single entire solution
with the prescribed initial state. -/
theorem entire_of_curvature_bound {a b : ℂ} {u : State} (localEx : UniformLocalExistence a b)
    (bound : ∀R : ℝ,0<R → ∃M : ℝ,∀r : ℝ,0<r → r≤R →
      ∀Y : ℂ→State,Y 0=u → Solves a b Y (ball 0 r) → ∀z∈ball (0:ℂ) r,‖Y z 0‖≤M) :
    ∃Y : ℂ→State,Y 0=u ∧ Solves a b Y univ := by
  let U:=fun n:ℕ=>ball (0:ℂ) ((n:ℝ)+1)
  choose Y zero sol using fun n:ℕ=>arbitrary_disk_of_curvature_bound localEx bound
    (R:=(n:ℝ)+1) (by positivity)
  have center (n : ℕ) : 0∈U n := mem_ball_self (by positivity)
  obtain ⟨Z,sz,ag⟩:=glue_solutions U Y (fun _=>isOpen_ball) sol (fun i j=>
    (sol i).overlap (sol j) isOpen_ball isOpen_ball (convex_ball _ _) (convex_ball _ _)
      (center i) (center j) ((zero i).trans (zero j).symm))
  refine ⟨Z,(ag 0 (center 0)).trans (zero 0),sz.mono ?_⟩
  intro z _
  obtain ⟨n,hn⟩:=exists_nat_gt ‖z‖
  exact mem_iUnion.mpr ⟨n,by simp only [U,mem_ball,dist_zero_right];linarith⟩

end ClosedSimilarity.ComplexStress

