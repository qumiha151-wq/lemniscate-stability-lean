import SolitonClassification.PhysicalCurvatureSampling
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Finite-order measurements for the real support ODE. -/
noncomputable section
namespace ClosedSimilarity.JetSampling
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {a b L : ℝ} (u : PeriodicSupportProfile a b L)

def sample (s : ℝ) (n : ℕ) := iteratedDeriv n u.k s

def coordinate0 (s : ℝ) : ℝ :=
  u.k s

def coordinate1 (s : ℝ) : ℝ :=
  u.v s

def coordinate2 (s : ℝ) : ℝ :=
  (-1/2:ℝ) * u.k s^3 + (-1:ℝ) * a * u.p s + (-1:ℝ) * b * u.q s

def coordinate3 (s : ℝ) : ℝ :=
  (-3/2:ℝ) * u.k s^2 * u.v s + (-1:ℝ) * b * u.k s * u.p s + a * u.k s * u.q s + (-1:ℝ) * b

def coordinate4 (s : ℝ) : ℝ :=
  (3/4:ℝ) * u.k s^5 + (5/2:ℝ) * a * u.k s^2 * u.p s + (5/2:ℝ) * b * u.k s^2 * u.q s + (-3:ℝ) * u.k s * u.v s^2 + a * u.k s + (-1:ℝ) * b * u.v s * u.p s + a * u.v s * u.q s

def coordinate5 (s : ℝ) : ℝ :=
  (27/4:ℝ) * u.k s^4 * u.v s + (3:ℝ) * b * u.k s^3 * u.p s + (-3:ℝ) * a * u.k s^3 * u.q s + (5/2:ℝ) * b * u.k s^2 + (12:ℝ) * a * u.k s * u.v s * u.p s + (12:ℝ) * b * u.k s * u.v s * u.q s + (-3:ℝ) * u.v s^3 + (2:ℝ) * a * u.v s + a * b * u.p s^2 + (-1:ℝ) * a^2 * u.p s * u.q s + b^2 * u.p s * u.q s + (-1:ℝ) * a * b * u.q s^2

def coordinate6 (s : ℝ) : ℝ :=
  (-27/8:ℝ) * u.k s^7 + (-63/4:ℝ) * a * u.k s^4 * u.p s + (-63/4:ℝ) * b * u.k s^4 * u.q s + (63/2:ℝ) * u.k s^3 * u.v s^2 + (-4:ℝ) * a * u.k s^3 + (21:ℝ) * b * u.k s^2 * u.v s * u.p s + (-21:ℝ) * a * u.k s^2 * u.v s * u.q s + (17:ℝ) * b * u.k s * u.v s + (-13:ℝ) * a^2 * u.k s * u.p s^2 + b^2 * u.k s * u.p s^2 + (-28:ℝ) * a * b * u.k s * u.p s * u.q s + a^2 * u.k s * u.q s^2 + (-13:ℝ) * b^2 * u.k s * u.q s^2 + (21:ℝ) * a * u.v s^2 * u.p s + (21:ℝ) * b * u.v s^2 * u.q s + (-3:ℝ) * a^2 * u.p s + b^2 * u.p s + (-4:ℝ) * a * b * u.q s

def coordinate7 (s : ℝ) : ℝ :=
  (-441/8:ℝ) * u.k s^6 * u.v s + (-105/4:ℝ) * b * u.k s^5 * u.p s + (105/4:ℝ) * a * u.k s^5 * u.q s + (-97/4:ℝ) * b * u.k s^4 + (-168:ℝ) * a * u.k s^3 * u.v s * u.p s + (-168:ℝ) * b * u.k s^3 * u.v s * u.q s + (189/2:ℝ) * u.k s^2 * u.v s^3 + (-33:ℝ) * a * u.k s^2 * u.v s + (-49:ℝ) * a * b * u.k s^2 * u.p s^2 + (49:ℝ) * a^2 * u.k s^2 * u.p s * u.q s + (-49:ℝ) * b^2 * u.k s^2 * u.p s * u.q s + (49:ℝ) * a * b * u.k s^2 * u.q s^2 + (63:ℝ) * b * u.k s * u.v s^2 * u.p s + (-63:ℝ) * a * u.k s * u.v s^2 * u.q s + (-49:ℝ) * a * b * u.k s * u.p s + (5:ℝ) * a^2 * u.k s * u.q s + (-44:ℝ) * b^2 * u.k s * u.q s + (38:ℝ) * b * u.v s^2 + (-55:ℝ) * a^2 * u.v s * u.p s^2 + b^2 * u.v s * u.p s^2 + (-112:ℝ) * a * b * u.v s * u.p s * u.q s + a^2 * u.v s * u.q s^2 + (-55:ℝ) * b^2 * u.v s * u.q s^2 + (-4:ℝ) * a * b

def coordinate8 (s : ℝ) : ℝ :=
  (441/16:ℝ) * u.k s^9 + (1323/8:ℝ) * a * u.k s^6 * u.p s + (1323/8:ℝ) * b * u.k s^6 * u.q s + (-945/2:ℝ) * u.k s^5 * u.v s^2 + (171/4:ℝ) * a * u.k s^5 + (-1449/4:ℝ) * b * u.k s^4 * u.v s * u.p s + (1449/4:ℝ) * a * u.k s^4 * u.v s * u.q s + (-303:ℝ) * b * u.k s^3 * u.v s + (489/2:ℝ) * a^2 * u.k s^3 * u.p s^2 + (-99/2:ℝ) * b^2 * u.k s^3 * u.p s^2 + (588:ℝ) * a * b * u.k s^3 * u.p s * u.q s + (-99/2:ℝ) * a^2 * u.k s^3 * u.q s^2 + (489/2:ℝ) * b^2 * u.k s^3 * u.q s^2 + (-1701/2:ℝ) * a * u.k s^2 * u.v s^2 * u.p s + (-1701/2:ℝ) * b * u.k s^2 * u.v s^2 * u.q s + (87:ℝ) * a^2 * u.k s^2 * u.p s + (-93:ℝ) * b^2 * u.k s^2 * u.p s + (180:ℝ) * a * b * u.k s^2 * u.q s + (189:ℝ) * u.k s * u.v s^4 + (-129:ℝ) * a * u.k s * u.v s^2 + (-336:ℝ) * a * b * u.k s * u.v s * u.p s^2 + (336:ℝ) * a^2 * u.k s * u.v s * u.p s * u.q s + (-336:ℝ) * b^2 * u.k s * u.v s * u.p s * u.q s + (336:ℝ) * a * b * u.k s * u.v s * u.q s^2 + (5:ℝ) * a^2 * u.k s + (-44:ℝ) * b^2 * u.k s + (63:ℝ) * b * u.v s^3 * u.p s + (-63:ℝ) * a * u.v s^3 * u.q s + (-237:ℝ) * a * b * u.v s * u.p s + (7:ℝ) * a^2 * u.v s * u.q s + (-230:ℝ) * b^2 * u.v s * u.q s + (55:ℝ) * a^3 * u.p s^3 + (-1:ℝ) * a * b^2 * u.p s^3 + (167:ℝ) * a^2 * b * u.p s^2 * u.q s + (-1:ℝ) * b^3 * u.p s^2 * u.q s + (-1:ℝ) * a^3 * u.p s * u.q s^2 + (167:ℝ) * a * b^2 * u.p s * u.q s^2 + (-1:ℝ) * a^2 * b * u.q s^3 + (55:ℝ) * b^3 * u.q s^3

private theorem next0 (s : ℝ) : HasDerivAt (coordinate0 u) (coordinate1 u s) s := by
  exact u.dk s

private theorem next1 (s : ℝ) : HasDerivAt (coordinate1 u) (coordinate2 u s) s := by
  have h0 := (u.dv s)
  convert h0 using 1 <;> first | rfl | (dsimp [coordinate1,coordinate2]; ring)

private theorem next2 (s : ℝ) : HasDerivAt (coordinate2 u) (coordinate3 u s) s := by
  have h0 := ((hasDerivAt_const s ((-1/2:ℝ))).mul ((u.dk s).pow 3))
  have h1 := ((hasDerivAt_const s ((-1:ℝ) * a)).mul (u.dp s))
  have h2 := ((hasDerivAt_const s ((-1:ℝ) * b)).mul (u.dq s))
  convert ((h0.add h1).add h2) using 1 <;> first | rfl | (dsimp [coordinate2,coordinate3]; ring)

private theorem next3 (s : ℝ) : HasDerivAt (coordinate3 u) (coordinate4 u s) s := by
  have h0 := (((hasDerivAt_const s ((-3/2:ℝ))).mul ((u.dk s).pow 2)).mul (u.dv s))
  have h1 := (((hasDerivAt_const s ((-1:ℝ) * b)).mul (u.dk s)).mul (u.dp s))
  have h2 := (((hasDerivAt_const s (a)).mul (u.dk s)).mul (u.dq s))
  have h3 := (hasDerivAt_const s ((-1:ℝ) * b))
  convert (((h0.add h1).add h2).add h3) using 1 <;> first | rfl | (dsimp [coordinate3,coordinate4]; ring)

private theorem next4 (s : ℝ) : HasDerivAt (coordinate4 u) (coordinate5 u s) s := by
  have h0 := ((hasDerivAt_const s ((3/4:ℝ))).mul ((u.dk s).pow 5))
  have h1 := (((hasDerivAt_const s ((5/2:ℝ) * a)).mul ((u.dk s).pow 2)).mul (u.dp s))
  have h2 := (((hasDerivAt_const s ((5/2:ℝ) * b)).mul ((u.dk s).pow 2)).mul (u.dq s))
  have h3 := (((hasDerivAt_const s ((-3:ℝ))).mul (u.dk s)).mul ((u.dv s).pow 2))
  have h4 := ((hasDerivAt_const s (a)).mul (u.dk s))
  have h5 := (((hasDerivAt_const s ((-1:ℝ) * b)).mul (u.dv s)).mul (u.dp s))
  have h6 := (((hasDerivAt_const s (a)).mul (u.dv s)).mul (u.dq s))
  convert ((((((h0.add h1).add h2).add h3).add h4).add h5).add h6) using 1 <;> first | rfl | (dsimp [coordinate4,coordinate5]; ring)

private theorem next5 (s : ℝ) : HasDerivAt (coordinate5 u) (coordinate6 u s) s := by
  have h0 := (((hasDerivAt_const s ((27/4:ℝ))).mul ((u.dk s).pow 4)).mul (u.dv s))
  have h1 := (((hasDerivAt_const s ((3:ℝ) * b)).mul ((u.dk s).pow 3)).mul (u.dp s))
  have h2 := (((hasDerivAt_const s ((-3:ℝ) * a)).mul ((u.dk s).pow 3)).mul (u.dq s))
  have h3 := ((hasDerivAt_const s ((5/2:ℝ) * b)).mul ((u.dk s).pow 2))
  have h4 := ((((hasDerivAt_const s ((12:ℝ) * a)).mul (u.dk s)).mul (u.dv s)).mul (u.dp s))
  have h5 := ((((hasDerivAt_const s ((12:ℝ) * b)).mul (u.dk s)).mul (u.dv s)).mul (u.dq s))
  have h6 := ((hasDerivAt_const s ((-3:ℝ))).mul ((u.dv s).pow 3))
  have h7 := ((hasDerivAt_const s ((2:ℝ) * a)).mul (u.dv s))
  have h8 := ((hasDerivAt_const s (a * b)).mul ((u.dp s).pow 2))
  have h9 := (((hasDerivAt_const s ((-1:ℝ) * a^2)).mul (u.dp s)).mul (u.dq s))
  have h10 := (((hasDerivAt_const s (b^2)).mul (u.dp s)).mul (u.dq s))
  have h11 := ((hasDerivAt_const s ((-1:ℝ) * a * b)).mul ((u.dq s).pow 2))
  convert (((((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10).add h11) using 1 <;> first | rfl | (dsimp [coordinate5,coordinate6]; ring)

private theorem next6 (s : ℝ) : HasDerivAt (coordinate6 u) (coordinate7 u s) s := by
  have h0 := ((hasDerivAt_const s ((-27/8:ℝ))).mul ((u.dk s).pow 7))
  have h1 := (((hasDerivAt_const s ((-63/4:ℝ) * a)).mul ((u.dk s).pow 4)).mul (u.dp s))
  have h2 := (((hasDerivAt_const s ((-63/4:ℝ) * b)).mul ((u.dk s).pow 4)).mul (u.dq s))
  have h3 := (((hasDerivAt_const s ((63/2:ℝ))).mul ((u.dk s).pow 3)).mul ((u.dv s).pow 2))
  have h4 := ((hasDerivAt_const s ((-4:ℝ) * a)).mul ((u.dk s).pow 3))
  have h5 := ((((hasDerivAt_const s ((21:ℝ) * b)).mul ((u.dk s).pow 2)).mul (u.dv s)).mul (u.dp s))
  have h6 := ((((hasDerivAt_const s ((-21:ℝ) * a)).mul ((u.dk s).pow 2)).mul (u.dv s)).mul (u.dq s))
  have h7 := (((hasDerivAt_const s ((17:ℝ) * b)).mul (u.dk s)).mul (u.dv s))
  have h8 := (((hasDerivAt_const s ((-13:ℝ) * a^2)).mul (u.dk s)).mul ((u.dp s).pow 2))
  have h9 := (((hasDerivAt_const s (b^2)).mul (u.dk s)).mul ((u.dp s).pow 2))
  have h10 := ((((hasDerivAt_const s ((-28:ℝ) * a * b)).mul (u.dk s)).mul (u.dp s)).mul (u.dq s))
  have h11 := (((hasDerivAt_const s (a^2)).mul (u.dk s)).mul ((u.dq s).pow 2))
  have h12 := (((hasDerivAt_const s ((-13:ℝ) * b^2)).mul (u.dk s)).mul ((u.dq s).pow 2))
  have h13 := (((hasDerivAt_const s ((21:ℝ) * a)).mul ((u.dv s).pow 2)).mul (u.dp s))
  have h14 := (((hasDerivAt_const s ((21:ℝ) * b)).mul ((u.dv s).pow 2)).mul (u.dq s))
  have h15 := ((hasDerivAt_const s ((-3:ℝ) * a^2)).mul (u.dp s))
  have h16 := ((hasDerivAt_const s (b^2)).mul (u.dp s))
  have h17 := ((hasDerivAt_const s ((-4:ℝ) * a * b)).mul (u.dq s))
  convert (((((((((((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10).add h11).add h12).add h13).add h14).add h15).add h16).add h17) using 1 <;> first | rfl | (dsimp [coordinate6,coordinate7]; ring)

private theorem next7 (s : ℝ) : HasDerivAt (coordinate7 u) (coordinate8 u s) s := by
  have h0 := (((hasDerivAt_const s ((-441/8:ℝ))).mul ((u.dk s).pow 6)).mul (u.dv s))
  have h1 := (((hasDerivAt_const s ((-105/4:ℝ) * b)).mul ((u.dk s).pow 5)).mul (u.dp s))
  have h2 := (((hasDerivAt_const s ((105/4:ℝ) * a)).mul ((u.dk s).pow 5)).mul (u.dq s))
  have h3 := ((hasDerivAt_const s ((-97/4:ℝ) * b)).mul ((u.dk s).pow 4))
  have h4 := ((((hasDerivAt_const s ((-168:ℝ) * a)).mul ((u.dk s).pow 3)).mul (u.dv s)).mul (u.dp s))
  have h5 := ((((hasDerivAt_const s ((-168:ℝ) * b)).mul ((u.dk s).pow 3)).mul (u.dv s)).mul (u.dq s))
  have h6 := (((hasDerivAt_const s ((189/2:ℝ))).mul ((u.dk s).pow 2)).mul ((u.dv s).pow 3))
  have h7 := (((hasDerivAt_const s ((-33:ℝ) * a)).mul ((u.dk s).pow 2)).mul (u.dv s))
  have h8 := (((hasDerivAt_const s ((-49:ℝ) * a * b)).mul ((u.dk s).pow 2)).mul ((u.dp s).pow 2))
  have h9 := ((((hasDerivAt_const s ((49:ℝ) * a^2)).mul ((u.dk s).pow 2)).mul (u.dp s)).mul (u.dq s))
  have h10 := ((((hasDerivAt_const s ((-49:ℝ) * b^2)).mul ((u.dk s).pow 2)).mul (u.dp s)).mul (u.dq s))
  have h11 := (((hasDerivAt_const s ((49:ℝ) * a * b)).mul ((u.dk s).pow 2)).mul ((u.dq s).pow 2))
  have h12 := ((((hasDerivAt_const s ((63:ℝ) * b)).mul (u.dk s)).mul ((u.dv s).pow 2)).mul (u.dp s))
  have h13 := ((((hasDerivAt_const s ((-63:ℝ) * a)).mul (u.dk s)).mul ((u.dv s).pow 2)).mul (u.dq s))
  have h14 := (((hasDerivAt_const s ((-49:ℝ) * a * b)).mul (u.dk s)).mul (u.dp s))
  have h15 := (((hasDerivAt_const s ((5:ℝ) * a^2)).mul (u.dk s)).mul (u.dq s))
  have h16 := (((hasDerivAt_const s ((-44:ℝ) * b^2)).mul (u.dk s)).mul (u.dq s))
  have h17 := ((hasDerivAt_const s ((38:ℝ) * b)).mul ((u.dv s).pow 2))
  have h18 := (((hasDerivAt_const s ((-55:ℝ) * a^2)).mul (u.dv s)).mul ((u.dp s).pow 2))
  have h19 := (((hasDerivAt_const s (b^2)).mul (u.dv s)).mul ((u.dp s).pow 2))
  have h20 := ((((hasDerivAt_const s ((-112:ℝ) * a * b)).mul (u.dv s)).mul (u.dp s)).mul (u.dq s))
  have h21 := (((hasDerivAt_const s (a^2)).mul (u.dv s)).mul ((u.dq s).pow 2))
  have h22 := (((hasDerivAt_const s ((-55:ℝ) * b^2)).mul (u.dv s)).mul ((u.dq s).pow 2))
  have h23 := (hasDerivAt_const s ((-4:ℝ) * a * b))
  convert (((((((((((((((((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10).add h11).add h12).add h13).add h14).add h15).add h16).add h17).add h18).add h19).add h20).add h21).add h22).add h23) using 1 <;> first | rfl | (dsimp [coordinate7,coordinate8]; ring)

theorem eval0 : iteratedDeriv 0 u.k=coordinate0 u := rfl

theorem eval1 : iteratedDeriv 1 u.k=coordinate1 u := by
  rw [show (1:ℕ)=0+1 by decide,iteratedDeriv_succ,eval0]
  exact funext fun s=>(next0 u s).deriv

theorem eval2 : iteratedDeriv 2 u.k=coordinate2 u := by
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,eval1]
  exact funext fun s=>(next1 u s).deriv

theorem eval3 : iteratedDeriv 3 u.k=coordinate3 u := by
  rw [show (3:ℕ)=2+1 by decide,iteratedDeriv_succ,eval2]
  exact funext fun s=>(next2 u s).deriv

theorem eval4 : iteratedDeriv 4 u.k=coordinate4 u := by
  rw [show (4:ℕ)=3+1 by decide,iteratedDeriv_succ,eval3]
  exact funext fun s=>(next3 u s).deriv

theorem eval5 : iteratedDeriv 5 u.k=coordinate5 u := by
  rw [show (5:ℕ)=4+1 by decide,iteratedDeriv_succ,eval4]
  exact funext fun s=>(next4 u s).deriv

theorem eval6 : iteratedDeriv 6 u.k=coordinate6 u := by
  rw [show (6:ℕ)=5+1 by decide,iteratedDeriv_succ,eval5]
  exact funext fun s=>(next5 u s).deriv

theorem eval7 : iteratedDeriv 7 u.k=coordinate7 u := by
  rw [show (7:ℕ)=6+1 by decide,iteratedDeriv_succ,eval6]
  exact funext fun s=>(next6 u s).deriv

theorem eval8 : iteratedDeriv 8 u.k=coordinate8 u := by
  rw [show (8:ℕ)=7+1 by decide,iteratedDeriv_succ,eval7]
  exact funext fun s=>(next7 u s).deriv

def squareRow (z : ℕ→ℝ) : ℕ→ℝ
  | 0 => z 0^2
  | 1 => (2:ℝ) * z 0 * z 1
  | 2 => (2:ℝ) * z 0 * z 2 + (2:ℝ) * z 1^2
  | 3 => (2:ℝ) * z 0 * z 3 + (6:ℝ) * z 1 * z 2
  | 4 => (2:ℝ) * z 0 * z 4 + (8:ℝ) * z 1 * z 3 + (6:ℝ) * z 2^2
  | 5 => (2:ℝ) * z 0 * z 5 + (10:ℝ) * z 1 * z 4 + (20:ℝ) * z 2 * z 3
  | 6 => (2:ℝ) * z 0 * z 6 + (12:ℝ) * z 1 * z 5 + (30:ℝ) * z 2 * z 4 + (20:ℝ) * z 3^2
  | _ => 0

def loadRow (z : ℕ→ℝ) : ℕ→ℝ
  | 0 => (1/2:ℝ) * z 0^6 + (5/2:ℝ) * z 0^3 * z 2 + (3/2:ℝ) * z 0^2 * z 1^2 + z 0 * z 4 + (-1:ℝ) * z 1 * z 3
  | 1 => (3:ℝ) * z 0^5 * z 1 + (5/2:ℝ) * z 0^3 * z 3 + (21/2:ℝ) * z 0^2 * z 1 * z 2 + (3:ℝ) * z 0 * z 1^3 + z 0 * z 5 + (-1:ℝ) * z 2 * z 3
  | 2 => (3:ℝ) * z 0^5 * z 2 + (15:ℝ) * z 0^4 * z 1^2 + (5/2:ℝ) * z 0^3 * z 4 + (18:ℝ) * z 0^2 * z 1 * z 3 + (21/2:ℝ) * z 0^2 * z 2^2 + (30:ℝ) * z 0 * z 1^2 * z 2 + z 0 * z 6 + (3:ℝ) * z 1^4 + z 1 * z 5 + (-1:ℝ) * z 2 * z 4 + (-1:ℝ) * z 3^2
  | 3 => (3:ℝ) * z 0^5 * z 3 + (45:ℝ) * z 0^4 * z 1 * z 2 + (60:ℝ) * z 0^3 * z 1^3 + (5/2:ℝ) * z 0^3 * z 5 + (51/2:ℝ) * z 0^2 * z 1 * z 4 + (39:ℝ) * z 0^2 * z 2 * z 3 + (66:ℝ) * z 0 * z 1^2 * z 3 + (81:ℝ) * z 0 * z 1 * z 2^2 + z 0 * z 7 + (42:ℝ) * z 1^3 * z 2 + (2:ℝ) * z 1 * z 6 + (-3:ℝ) * z 3 * z 4
  | 4 => (3:ℝ) * z 0^5 * z 4 + (60:ℝ) * z 0^4 * z 1 * z 3 + (45:ℝ) * z 0^4 * z 2^2 + (360:ℝ) * z 0^3 * z 1^2 * z 2 + (5/2:ℝ) * z 0^3 * z 6 + (180:ℝ) * z 0^2 * z 1^4 + (33:ℝ) * z 0^2 * z 1 * z 5 + (129/2:ℝ) * z 0^2 * z 2 * z 4 + (39:ℝ) * z 0^2 * z 3^2 + (117:ℝ) * z 0 * z 1^2 * z 4 + (372:ℝ) * z 0 * z 1 * z 2 * z 3 + (81:ℝ) * z 0 * z 2^3 + z 0 * z 8 + (108:ℝ) * z 1^3 * z 3 + (207:ℝ) * z 1^2 * z 2^2 + (3:ℝ) * z 1 * z 7 + (2:ℝ) * z 2 * z 6 + (-3:ℝ) * z 3 * z 5 + (-3:ℝ) * z 4^2
  | 5 => (3:ℝ) * z 0^5 * z 5 + (75:ℝ) * z 0^4 * z 1 * z 4 + (150:ℝ) * z 0^4 * z 2 * z 3 + (600:ℝ) * z 0^3 * z 1^2 * z 3 + (900:ℝ) * z 0^3 * z 1 * z 2^2 + (5/2:ℝ) * z 0^3 * z 7 + (1800:ℝ) * z 0^2 * z 1^3 * z 2 + (81/2:ℝ) * z 0^2 * z 1 * z 6 + (195/2:ℝ) * z 0^2 * z 2 * z 5 + (285/2:ℝ) * z 0^2 * z 3 * z 4 + (360:ℝ) * z 0 * z 1^5 + (183:ℝ) * z 0 * z 1^2 * z 5 + (735:ℝ) * z 0 * z 1 * z 2 * z 4 + (450:ℝ) * z 0 * z 1 * z 3^2 + (615:ℝ) * z 0 * z 2^2 * z 3 + (225:ℝ) * z 1^3 * z 4 + (1110:ℝ) * z 1^2 * z 2 * z 3 + (495:ℝ) * z 1 * z 2^3 + (4:ℝ) * z 1 * z 8 + (5:ℝ) * z 2 * z 7 + (-1:ℝ) * z 3 * z 6 + (-9:ℝ) * z 4 * z 5
  | 6 => (3:ℝ) * z 0^5 * z 6 + (90:ℝ) * z 0^4 * z 1 * z 5 + (225:ℝ) * z 0^4 * z 2 * z 4 + (150:ℝ) * z 0^4 * z 3^2 + (900:ℝ) * z 0^3 * z 1^2 * z 4 + (3600:ℝ) * z 0^3 * z 1 * z 2 * z 3 + (900:ℝ) * z 0^3 * z 2^3 + (5/2:ℝ) * z 0^3 * z 8 + (3600:ℝ) * z 0^2 * z 1^3 * z 3 + (8100:ℝ) * z 0^2 * z 1^2 * z 2^2 + (48:ℝ) * z 0^2 * z 1 * z 7 + (138:ℝ) * z 0^2 * z 2 * z 6 + (240:ℝ) * z 0^2 * z 3 * z 5 + (285/2:ℝ) * z 0^2 * z 4^2 + (5400:ℝ) * z 0 * z 1^4 * z 2 + (264:ℝ) * z 0 * z 1^2 * z 6 + (1296:ℝ) * z 0 * z 1 * z 2 * z 5 + (1920:ℝ) * z 0 * z 1 * z 3 * z 4 + (1350:ℝ) * z 0 * z 2^2 * z 4 + (1680:ℝ) * z 0 * z 2 * z 3^2 + (360:ℝ) * z 1^6 + (408:ℝ) * z 1^3 * z 5 + (2520:ℝ) * z 1^2 * z 2 * z 4 + (1560:ℝ) * z 1^2 * z 3^2 + (4320:ℝ) * z 1 * z 2^2 * z 3 + (495:ℝ) * z 2^4 + (9:ℝ) * z 2 * z 8 + (4:ℝ) * z 3 * z 7 + (-10:ℝ) * z 4 * z 6 + (-9:ℝ) * z 5^2
  | _ => 0

theorem measurement0 (s : ℝ) :
    loadRow (sample u s) 0=a*squareRow (sample u s) 0+b*sample u s 1 := by
  simp only [loadRow,squareRow,sample,eval0,eval1,eval2,eval3,eval4]
  dsimp only [coordinate0,coordinate1,coordinate2,coordinate3,coordinate4]
  ring

theorem measurement1 (s : ℝ) :
    loadRow (sample u s) 1=a*squareRow (sample u s) 1+b*sample u s 2 := by
  simp only [loadRow,squareRow,sample,eval0,eval1,eval2,eval3,eval5]
  dsimp only [coordinate0,coordinate1,coordinate2,coordinate3,coordinate4,coordinate5]
  ring

theorem measurement2 (s : ℝ) :
    loadRow (sample u s) 2=a*squareRow (sample u s) 2+b*sample u s 3 := by
  simp only [loadRow,squareRow,sample,eval0,eval1,eval2,eval3,eval4,eval5,eval6]
  dsimp only [coordinate0,coordinate1,coordinate2,coordinate3,coordinate4,coordinate5,coordinate6]
  ring

theorem measurement3 (s : ℝ) :
    loadRow (sample u s) 3=a*squareRow (sample u s) 3+b*sample u s 4 := by
  simp only [loadRow,squareRow,sample,eval0,eval1,eval2,eval3,eval4,eval5,eval6,eval7]
  dsimp only [coordinate0,coordinate1,coordinate2,coordinate3,coordinate4,coordinate5,coordinate6,coordinate7]
  ring

theorem measurement4 (s : ℝ) :
    loadRow (sample u s) 4=a*squareRow (sample u s) 4+b*sample u s 5 := by
  simp only [loadRow,squareRow,sample,eval0,eval1,eval2,eval3,eval4,eval5,eval6,eval7,eval8]
  dsimp only [coordinate0,coordinate1,coordinate2,coordinate3,coordinate4,coordinate5,coordinate6,coordinate7,coordinate8]
  ring

theorem measurement6 (s : ℝ) (hk : u.k s=0) (hv : u.v s=0) :
    loadRow (sample u s) 6=a*squareRow (sample u s) 6+b*sample u s 7 := by
  simp only [loadRow,squareRow,sample,eval0,eval1,eval2,eval3,eval4,eval5,eval6,eval7,eval8]
  dsimp only [coordinate0,coordinate1,coordinate2,coordinate3,coordinate4,coordinate5,coordinate6,coordinate7,coordinate8]
  rw [hk,hv]
  ring

theorem sharp_sample_0 {L : ℝ} (u : PeriodicSupportProfile (25:ℝ) (0:ℝ) L) (s : ℝ)
    (hk : u.k s=1) (hv : u.v s=1) (hp : u.p s=(-1/10:ℝ)) (hq : u.q s=(3/10:ℝ)) :
    sample u s 0=(1) ∧ sample u s 1=(1) ∧ sample u s 2=(2) ∧ sample u s 3=(6) ∧ sample u s 4=(24) ∧ sample u s 5=(20) ∧ sample u s 6=(-80) ∧ sample u s 7=(-910) ∧ sample u s 8=(-7730) := by
  norm_num [sample,eval0,coordinate0,eval1,coordinate1,eval2,coordinate2,eval3,coordinate3,eval4,coordinate4,eval5,coordinate5,eval6,coordinate6,eval7,coordinate7,eval8,coordinate8,(u.dk s).deriv,hk,hv,hp,hq]

theorem sharp_sample_1 {L : ℝ} (u : PeriodicSupportProfile (24:ℝ) (1:ℝ) L) (s : ℝ)
    (hk : u.k s=1) (hv : u.v s=1) (hp : u.p s=(-137/1154:ℝ)) (hq : u.q s=(403/1154:ℝ)) :
    sample u s 0=(1) ∧ sample u s 1=(1) ∧ sample u s 2=(2) ∧ sample u s 3=(6) ∧ sample u s 4=(24) ∧ sample u s 5=(20) ∧ sample u s 6=(-80) ∧ sample u s 7=(-910) ∧ sample u s 8=(-7830) := by
  norm_num [sample,eval0,coordinate0,eval1,coordinate1,eval2,coordinate2,eval3,coordinate3,eval4,coordinate4,eval5,coordinate5,eval6,coordinate6,eval7,coordinate7,eval8,coordinate8,(u.dk s).deriv,hk,hv,hp,hq]

#print axioms measurement4
#print axioms measurement6
#print axioms sharp_sample_0
#print axioms sharp_sample_1
end ClosedSimilarity.JetSampling
