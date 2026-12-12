import LengthGrowth.ActualFlow.ShortComparison
import LengthGrowth.ActualFlow.ShortLast
import LengthGrowth.ActualFlow.ShortSemigroup
noncomputable section
open Real Set
namespace LengthGrowth.RotatingFront.Short
open Matching Tail

open Budget

def Rows (i : ℕ) (y : State) :=
  if i < 30 then EarlyRows y (mu i) else LateRows y (mu i)

/-- The local polynomial checks should produce these data. There is no
unknown solution or spectral hypothesis in this input. -/
structure Certificate extends Trial where
  rows : ∀ i, i < 64 → ∀ s ∈ Ioo (t i) (t (i+1)), Rows i (Y s)
  start : ∀ v, flip (Y 0 + W 0 v) = Y 0 + W 0 v
  stopY : Y 48 = Y48
  stopW : W 48 = W48

theorem mesh_cover {s : ℝ} (hs : s ∈ Icc (0:ℝ) 48) :
    ∃ i, i < 64 ∧ s ∈ Icc (t i) (t (i+1)) := by
  have aux (n : ℕ) (hn : n < 64) (h : s ≤ t (n+1)) :
      ∃ i, i < 64 ∧ s ∈ Icc (t i) (t (i+1)) := by
    induction n with
    | zero =>
      exact ⟨0,hn,by rw [t_zero]; exact ⟨hs.1,h⟩⟩
    | succ n ih =>
      rcases le_total s (t (n+1)) with h' | h'
      · exact ih (by omega) h'
      · exact ⟨_,hn,h',h⟩
  exact aux 63 (by decide) (by rw [show 63+1 = (64:ℕ) by rfl,t_last]; exact hs.2)

namespace Certificate
variable (p : Certificate)

theorem prefix_bound {α : ℝ} (H : RealPlanes.Root seedW α) : Prefix H p.Y := by
  intro i hi s hs
  have hμ := (bounds i hi).2.1
  have g : ∀ r ∈ Ioo (t i) s, Rows i (p.Y r) :=
    fun r hr => p.rows i hi r ⟨hr.1,hr.2.trans_le hs.2⟩
  unfold control
  split
  next h => exact early_bound hμ (by simpa only [Rows,if_pos h] using g)
  next h => exact late_bound H hμ (by simpa only [Rows,if_neg h] using g)

theorem enclosure (v : V2) (hv : ‖v‖ ≤ shot) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 48) :
    ‖p.path v s - p.Y s‖ ≤ 61 / 10^9 := by
  obtain ⟨α,H⟩ := RealPlanes.exists_root (o := seedW) (by norm_num [seedW])
  obtain ⟨i,hi,h⟩ := mesh_cover hs
  obtain ⟨ht,_,_,_,hz,_,hd⟩ := bounds i hi
  have hw : ‖p.W s‖ ≤ Z i := by
    have hc : IsClosed {s : ℝ | ‖p.W s‖ ≤ Z i} :=
      isClosed_le p.frame.norm continuous_const
    exact closure_minimal
      (show Ioo (t i) (t (i+1)) ⊆ {s : ℝ | ‖p.W s‖ ≤ Z i} from
        fun r hr => (p.local_test i hi r hr).2.1) hc
      (show s ∈ closure (Ioo (t i) (t (i+1))) by rw [closure_Ioo ht.ne]; exact h)
  have e := p.individual H (p.prefix_bound H) hv i hi s h
  rw [mul_one] at e
  apply (p.deviation_bound _ hi hw hv e.le).trans
  unfold radius shot
  linarith only [hz,hd]

def endpoint : Endpoint where
  x₀ := readout Y48
  W := W48
  e := fun v => p.err v 48
  nominal := last_nominal
  residual := last_residual
  response := last_response
  columns := last_columns
  freq := last_freq
  size := by
    intro v hv
    obtain ⟨α,H⟩ := RealPlanes.exists_root (o := seedW) (by norm_num [seedW])
    simpa only [mul_one] using Within.last_bound H (p.individual H (p.prefix_bound H) hv) zero_le_one
  lip := by
    intro v u hv hu
    by_cases ne : v = u
    · simp [ne]
    obtain ⟨α,H⟩ := RealPlanes.exists_root (o := seedW) (by norm_num [seedW])
    have h := Within.last_bound H (p.difference H (p.prefix_bound H) hv hu ne)
      (div_nonneg (norm_nonneg _) shot_pos.le)
    apply h.trans
    unfold shot
    exact le_of_eq (by ring)

theorem readout_error (y Y w : State) (h : y 4 = Y 4 + w 4) :
    readout y = readout Y + extract w + head4 (y-Y-w) := by
  apply eq4
  · change y 0-1 = Y 0-1 + w 0 + (y 0-Y 0-w 0)
    ring
  · change y 1 = Y 1 + w 1 + (y 1-Y 1-w 1)
    ring
  · change y 2-1/2 = Y 2-1/2 + w 2 + (y 2-Y 2-w 2)
    ring
  · change y 3+y 4 = Y 3+Y 4 + (w 3+w 4) + (y 3-Y 3-w 3)
    rw [h]
    ring

def arc : FiniteArc p.endpoint where
  y := p.path
  deriv v _ s _ := p.derivative v s
  symmetry v _ := by rw [p.initial]; exact p.start v
  offset v _ := by
    change readout (p.path v 48) = readout Y48 + extract (W48 v) + p.err v 48
    rw [←p.stopY,←p.stopW]
    exact readout_error _ _ _ (p.frequency v 48)
  frequency v _ := by
    change p.path v 48 4 = seedW + W48 v 4
    rw [p.frequency,p.stopY,p.stopW,last_omega]

theorem realizes : Realized p.arc := RealPlanes.short_profile p.arc

/-- From first-order tests on a continuous trial to the actual rotating
profile, with a uniform bound across the joins and decay on the tail. -/
theorem profile_exists :
    ∃ (a : Profile) (v : V2), ‖v‖ ≤ shot ∧
      a.k 0 = 0 ∧ a.F 0 = 0 ∧ a.G 0 = 0 ∧ a.w = seedW + W48 v 4 ∧
      profileState a 0 = p.init v ∧
      (∀ s ∈ Icc (0 : ℝ) 48, ‖profileState a s - p.Y s‖ ≤ 61/10^9) ∧
      (∀ s, 0 ≤ s → profileState a (-s) = flip (profileState a s)) ∧
      ∀ t, 0 ≤ t → ‖readout (profileState a (48+t))‖ ≤ tube * Real.exp (-t/5) := by
  obtain ⟨a,v,hv,hk,hf,hg,hw,ha,hs,ht⟩ := p.realizes
  refine ⟨a,v,hv,hk,hf,hg,hw,(ha 0 (by constructor <;> norm_num)).trans (p.initial v),?_,hs,ht⟩
  intro s h
  rw [ha s h]
  exact p.enclosure v hv s h

end Certificate

end LengthGrowth.RotatingFront.Short

#print axioms LengthGrowth.RotatingFront.Short.Certificate.profile_exists
