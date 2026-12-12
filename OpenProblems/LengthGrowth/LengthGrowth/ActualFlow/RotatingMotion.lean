import LengthGrowth.ActualFlow.RotatingGlue
import LengthGrowth.ActualFlow.RotatingEndpoint

noncomputable section
open Set Filter Topology
namespace LengthGrowth.RotatingFront.Matching

abbrev State := Fin 5 → ℝ

def motion (x : State) : State :=
  ![x 1, x 2 - x 0^3/2, x 0*x 3+x 4, 1/2-x 0*x 2, 0]

def field (x : State) : State := ((1:ℝ)/8) • motion x

theorem field_cont : Continuous field := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [field,motion] <;> fun_prop

def flip (x : State) : State := ![-x 0,x 1,-x 2,-x 3,x 4]
def join (x : ℝ → State) (t : ℝ) := if 0 ≤ t then x t else flip (x (-t))

theorem flip_deriv {x : ℝ → State} {t : ℝ}
    (h : HasDerivAt x (motion (x (-t))) (-t)) :
    HasDerivAt (fun s => flip (x (-s))) (motion (flip (x (-t)))) t := by
  have h' := hasDerivAt_pi.mp (h.scomp t (hasDerivAt_id' t).neg)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · apply (h' 0).neg.congr_deriv
    simp [motion,flip]
  · apply (h' 1).congr_deriv
    simp [motion,flip]
    ring
  · apply (h' 2).neg.congr_deriv
    simp [motion,flip]
  · apply (h' 3).neg.congr_deriv
    simp [motion,flip]
  · apply (h' 4).congr_deriv
    simp [motion,flip]

theorem reflected {x : ℝ → State} (init : flip (x 0) = x 0)
    (dx : ∀ t, 0 ≤ t → HasDerivAt x (motion (x t)) t) (t : ℝ) :
    HasDerivAt (join x) (motion (join x t)) t := by
  have pos (s : ℝ) (hs : 0 ≤ s) : join x s = x s := if_pos hs
  have neg (s : ℝ) (hs : s ≤ 0) : join x s = flip (x (-s)) := by
    rcases hs.eq_or_lt with rfl|h
    · simp [join,init]
    · exact if_neg h.not_ge
  have dl (s : ℝ) (hs : s ≤ 0) :
      HasDerivWithinAt (join x) (motion (join x s)) (Iic 0) s := by
    rw [neg s hs]
    exact (flip_deriv (dx (-s) (neg_nonneg.mpr hs))).hasDerivWithinAt.congr_of_mem neg hs
  have dr (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt (join x) (motion (join x s)) (Ici 0) s := by
    rw [pos s hs]
    exact (dx s hs).hasDerivWithinAt.congr_of_mem pos hs
  rcases lt_trichotomy t 0 with h|h|h
  · exact (dl t h.le).hasDerivAt (Iic_mem_nhds h)
  · subst t
    apply ((dl 0 le_rfl).union (dr 0 le_rfl)).hasDerivAt
    rw [Iic_union_Ici]
    exact univ_mem
  · exact (dr t h.le).hasDerivAt (Ici_mem_nhds h)

theorem profile_of_motion {x : ℝ → State}
    (dx : ∀ t, HasDerivAt x (motion (x t)) t) :
    ∃ a : Profile, a.w = x 0 4 ∧ ∀ t, a.k t = x t 0 ∧ a.p t = x t 1 ∧
      a.F t = x t 2 ∧ a.G t = x t 3 := by
  have dw (t : ℝ) : HasDerivAt (fun s => x s 4) 0 t :=
    hasDerivAt_pi.mp (dx t) 4
  have eq (t : ℝ) : x t 4 = x 0 4 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => x t 4) (f' := fun _ => (0:ℝ)) (a := 0) (b := t)
      (fun t _ => dw t) (continuous_const.intervalIntegrable ..)
    exact sub_eq_zero.mp (by simpa using h.symm)
  let a : Profile := {
    k := fun t => x t 0
    p := fun t => x t 1
    F := fun t => x t 2
    G := fun t => x t 3
    w := x 0 4
    dk := fun t => hasDerivAt_pi.mp (dx t) 0
    dp := fun t => hasDerivAt_pi.mp (dx t) 1
    dF := fun t => by rw [←eq t]; exact hasDerivAt_pi.mp (dx t) 2
    dG := fun t => hasDerivAt_pi.mp (dx t) 3 }
  exact ⟨a,rfl,fun t => ⟨rfl,rfl,rfl,rfl⟩⟩

/-- Convert unit mesh time back to arclength and extend the solution to
negative arclength by the exact reversing symmetry of the five-state ODE. -/
theorem profile_of_forward {y : ℝ → State}
    (start : flip (y 0) = y 0)
    (dy : ∀ t, 0 ≤ t → HasDerivAt y (field (y t)) t) :
    ∃ a : Profile, a.w = y 0 4 ∧
      ∀ s, 0 ≤ s → a.k s = y (8*s) 0 ∧ a.p s = y (8*s) 1 ∧
        a.F s = y (8*s) 2 ∧ a.G s = y (8*s) 3 ∧
        a.k (-s) = -a.k s ∧ a.p (-s) = a.p s ∧ a.F (-s) = -a.F s ∧ a.G (-s) = -a.G s := by
  let x (s : ℝ) := y (8*s)
  have d (s : ℝ) (hs : 0 ≤ s) : HasDerivAt x (motion (x s)) s := by
    apply ((dy _ (by positivity : 0 ≤ 8*s)).scomp s
      ((hasDerivAt_id' s).const_mul 8)).congr_deriv
    change (8*(1:ℝ)) • (((1:ℝ)/8) • motion (x s)) = _
    rw [smul_smul]
    norm_num
  have init : flip (x 0) = x 0 := by simpa [x] using start
  obtain ⟨a,hw,h⟩ := profile_of_motion (reflected init d)
  refine ⟨a,by simpa [join,x] using hw,?_⟩
  intro s hs
  have A := h s
  have B := h (-s)
  have a₁ : join x s = y (8*s) := if_pos hs
  have a₂ : join x (-s) = flip (y (8*s)) := by
    rcases hs.eq_or_lt with rfl|hp
    · simp [join,x,start]
    simp [join,hp,x]
  rw [a₁] at A
  rw [a₂] at B
  obtain ⟨e,f,g,k⟩ := A
  obtain ⟨l,m,n,o⟩ := B
  simp [e,f,g,k,l,m,n,o,flip]

end LengthGrowth.RotatingFront.Matching
#print axioms LengthGrowth.RotatingFront.Matching.profile_of_forward
