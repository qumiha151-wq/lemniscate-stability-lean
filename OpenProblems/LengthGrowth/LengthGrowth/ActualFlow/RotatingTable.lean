import LengthGrowth.ActualFlow.RotatingShoot
import LengthGrowth.ActualFlow.RotatingNominal
import LengthGrowth.ActualFlow.TailSpectral

noncomputable section
namespace LengthGrowth.RotatingFront.Matching
open Tail

def seedP : ℝ := -809035527403023281106366189113116557190 / 2^128

/-- Only the initial slope and rotation rate may vary. -/
def adjustable : Submodule ℝ State where
  carrier := {u | u 0 = 0 ∧ u 2 = 0 ∧ u 3 = 0}
  zero_mem' := ⟨rfl,rfl,rfl⟩
  add_mem' := by
    rintro u v ⟨a,b,c⟩ ⟨d,e,f⟩
    simp [a,b,c,d,e,f]
  smul_mem' := by
    rintro r u ⟨a,b,c⟩
    simp [a,b,c]

/-- A finite mesh with its linear Green columns. Both the polynomial
and the algebraic estimates are evaluated at nominal data only. -/
structure Table (n : ℕ) (w : ℝ) (P : V4 →L[ℝ] V2) where
  count : n ≤ 896
  p : Fin (n+1) → State
  slab : Fin n → Nominal
  init : p 0 = ![0,seedP,0,0,w]
  fin : p (Fin.last n) 4 = w
  first : ∀ i, (slab i).q 0 = p i.castSucc
  last : ∀ i, (slab i).q 1 = p i.succ
  bx : ‖readout (p (Fin.last n))‖ ≤ radius
  residual : ‖P (readout (p (Fin.last n)))‖ ≤ 2/10^22
  columns : Columns (fun i => (slab i).V 1) adjustable (P.comp extract)

variable {n : ℕ} {w : ℝ} {P : V4 →L[ℝ] V2}

structure Traces (T : Table n w P) (a : Profile) : Prop where
  origin : a.k 0 = 0 ∧ a.F 0 = 0 ∧ a.G 0 = 0
  slope : |a.p 0-seedP| ≤ radius
  freq : |a.w-w| ≤ radius
  parity : ∀ s, 0 ≤ s → profileState a (-s) = flip (profileState a s)
  near : ∀ i : Fin n, ∀ t ∈ I,
    ‖profileState a ((i.val+t)/8) - (T.slab i).q t‖ ≤ 3/10^12
  far : ∀ s, (n:ℝ) ≤ 8*s →
    ‖readout (profileState a s)‖ ≤ B * Real.exp (-(8*s-n)/64)

theorem Table.realize (T : Table n w P)
    (hw : 11/100 ≤ w) (hw' : w ≤ 12/100)
    (close : ∀ a v : ℝ, 28/100 ≤ a → a ≤ 31/100 →
      16*a^2*((5/4+2*a^2)^2-2) = w^2 → v = 5/4+2*a^2-w/(4*a) →
      ‖P - boundary w a v‖ ≤ 1/10^30) :
    ∃ a : Profile, Traces T a := by
  obtain ⟨r,v,hr,hr',eq,hv,hb,D,hD,hS⟩ := Tail.spectral w hw hw'
  let d : Terminal State V4 V2 := {
    x₀ := readout (T.p (Fin.last n)), T := extract, Z := row 4, P := P
    B := boundary w r v, bx := T.bx, bt := extract_le, bz := row_le _
    bb := hb, close := close r v hr hr' eq hv, residual := T.residual }
  let m : Mesh field n d adjustable := {
    count := T.count, p := T.p, step := fun i => (T.slab i).toStep
    first := T.first, last := T.last, columns := T.columns }
  have e : D.A = linear (m.p (Fin.last n) 4) := by
    change D.A = linear (T.p _ 4)
    rw [T.fin,hD]
  obtain ⟨u,hu,init,y,y0,dy,hn,hf⟩ := shoot m rfl rfl rfl D e hS
  have corr (j : Fin 5) := (coord (u 0) j).trans ((norm_le_pi_norm u 0).trans hu)
  change y 0 = T.p 0 + u 0 at y0
  rw [T.init] at y0
  obtain ⟨k,f,g⟩ : u 0 0 = 0 ∧ u 0 2 = 0 ∧ u 0 3 = 0 := init
  have odd : flip (y 0) = y 0 := by
    funext i
    fin_cases i <;> simp [y0,flip,k,f,g]
  obtain ⟨a,same,par⟩ := odd_extension odd dy
  have eq0 := same 0 le_rfl
  rw [mul_zero,y0] at eq0
  have proj (i : Fin 5) := congrFun eq0 i
  refine ⟨a,⟨?_,?_,?_,par,?_,?_⟩⟩
  · exact ⟨by simpa [profileState,k] using proj 0, by simpa [profileState,f] using proj 2,
      by simpa [profileState,g] using proj 3⟩
  · have ep : a.p 0 = seedP+u 0 1 := proj 1
    rw [ep,add_sub_cancel_left]
    exact corr 1
  · have ew : a.w = w+u 0 4 := proj 4
    rw [ew,add_sub_cancel_left]
    exact corr 4
  · intro i t ht
    have h : 0 ≤ t := ht.1
    rw [same _ (by positivity),show 8*((i.val+t)/8) = i.val+t by ring]
    exact hn i t ht
  · intro s hs
    have h := hf (8*s-n) (by linarith)
    rw [show (n:ℝ)+(8*s-n) = 8*s by ring] at h
    rw [same s (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    exact h

end LengthGrowth.RotatingFront.Matching
#print axioms LengthGrowth.RotatingFront.Matching.Table.realize
