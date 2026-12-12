import LengthGrowth.ActualFlow.RotatingEmbed
import LengthGrowth.ActualFlow.RotatingFrame

noncomputable section
namespace LengthGrowth.RotatingFront.Matching
open Tail

theorem shoot {n : ℕ} {d : Terminal State V4 V2} {L : Submodule ℝ State}
    (m : Mesh field n d L)
    (off : d.x₀ = readout (m.p (Fin.last n)))
    (tx : d.T = extract) (tz : d.Z = row 4)
    (D : LinearData V4) (A : D.A = linear (m.p (Fin.last n) 4))
    (ker : ∀ v, d.B v = 0 → D.S v = v) :
    ∃ u : Fin (n+1) → State, ‖u‖ ≤ radius ∧ u 0 ∈ L ∧
      ∃ y : ℝ → State, y 0 = m.p 0 + u 0 ∧
        (∀ t, 0 ≤ t → HasDerivAt y (field (y t)) t) ∧
        (∀ i : Fin n, ∀ t ∈ I, ‖y ((i.val:ℝ)+t) - (m.step i).q t‖ ≤ 3/10^12) ∧
        ∀ t, 0 ≤ t → ‖readout (y ((n:ℝ)+t))‖ ≤ B * Real.exp (-t/64) := by
  obtain ⟨c, hc, lip⟩ := Tail.solve D polynomial
  let g : Graph V4 := {
    c := c
    size := fun x z hx hz => (hc x z hx hz).2.1
    lip := fun x y z w hx hy hz hw =>
      (lip x y z w hx hy hz hw).trans
        (mul_le_mul_of_nonneg_right (by norm_num) ((norm_nonneg _).trans (le_max_left ..))) }
  apply m.half_line g field_cont D.S ker (fun x z hx hz => (hc x z hx hz).1)
    (fun _ t y => ‖readout y‖ ≤ B * Real.exp (-t/64))
  intro v hv matchv
  obtain ⟨hx,hz⟩ := d.data hv
  obtain ⟨h, h0, dh⟩ := (hc _ _ hx hz).2.2
  have e : h 0 = readout (m.p (Fin.last n))+extract v :=
    h0.trans (matchv.symm.trans (by rw [Terminal.offset, off, tx]))
  let w := m.p (Fin.last n) 4
  refine ⟨fun t => embed (w+v 4) (h (t/8)), ?_, ?_⟩
  · simp only [zero_div, e]
    exact embed_read _ _
  intro t ht
  obtain ⟨b, de⟩ := dh (t/8) (by positivity)
  rw [A, tz] at de
  constructor
  · exact embed_deriv de
  · rw [read_embed]
    convert b using 3
    ring

def profileState (a : Profile) (s : ℝ) : State := ![a.k s,a.p s,a.F s,a.G s,a.w]

theorem odd_extension {y : ℝ → State}
    (start : flip (y 0) = y 0)
    (dy : ∀ t, 0 ≤ t → HasDerivAt y (field (y t)) t) :
    ∃ a : Profile, (∀ s, 0 ≤ s → profileState a s = y (8*s)) ∧
      ∀ s, 0 ≤ s → profileState a (-s) = flip (profileState a s) := by
  obtain ⟨a, aw, hs⟩ := profile_of_forward start dy
  refine ⟨a,?_,?_⟩
  · intro s h
    have fw : y (8*s) 4 = y 0 4 := by
      apply Frame.constant_on (f := fun t => y t 4) (by positivity)
      intro r hr
      simpa [field,motion] using hasDerivAt_pi.mp (dy r hr.1) 4
    obtain ⟨k,p,f,g,_⟩ := hs s h
    funext i
    fin_cases i <;> simp [profileState,k,p,f,g,aw,fw]
  · intro s h
    obtain ⟨_,_,_,_,k,p,f,g⟩ := hs s h
    funext i
    fin_cases i <;> simp [profileState,flip,k,p,f,g]

end LengthGrowth.RotatingFront.Matching
#print axioms LengthGrowth.RotatingFront.Matching.shoot
#print axioms LengthGrowth.RotatingFront.Matching.odd_extension
