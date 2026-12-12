import LengthGrowth.ActualFlow.ShortChain
import LengthGrowth.ActualFlow.ShortListBounds
import LengthGrowth.ActualFlow.ShortListPack
noncomputable section
open Real Set Polynomial
namespace LengthGrowth.RotatingFront.Short.Packed
open Matching Tail Signed

abbrev Series := Fin 5 → List ℤ

structure Raw where
  y : Series
  w : Fin 2 → Series
  a : ℤ
  b : ℤ

namespace Raw
def signCheck (i : ℕ) (y : Series) : Prop :=
  if i = 0 then listHi (y 1) < -2*grid
  else if i < 10 then 10*listHi (y 0) < -grid
  else if i = 10 then grid < listLo (y 1)
  else grid < 10*listLo (y 0)

def rateCheck (i : ℕ) (y : Series) : Prop :=
  let k := listMag (y 0) 0
  let M : ℤ := (Budget.row i).m
  if i < 30 then
    10^8 * earlyNum grid (listFloor (y 0)) k
      (listMag (y 2) 0) (listMag (y 3) 0) ≤ 4*grid^2*M
  else
    lateNum grid k (listMag (y 0) grid)
      (listMag (y 2) (grid/2)) (listMag (y 3) (-omegaInt)) ≤ grid^2*M

def checks (i : ℕ) (y : Series) : Prop :=
  signCheck i y ∧ 5*listMag (y 0) 0 ≤ 12*grid ∧ rateCheck i y

instance (i : ℕ) (y : Series) : Decidable (checks i y) := by
  unfold checks signCheck rateCheck
  dsimp only
  infer_instance


def decodeAll (y : Series) : VectorP := fun i => decode (y i)

def panel (p : Raw) : Panel :=
  ⟨decodeAll p.y, fun j => decodeAll (p.w j), p.a, p.b⟩

def direct (y : Series) (r : Fin 5) := listPack (y r)
def directD (i : ℕ) (y : Series) (r : Fin 5) := listPackDeriv (speed i) (y r)
def reverse (y : Series) (r : Fin 5) := listPackRev (y r)
def reverseD (i : ℕ) (y : Series) (r : Fin 5) := listPackRevDeriv (speed i) (y r)

def energyY (p : Raw) (i : ℕ) :=
  Ycalc (direct p.y) (directD i p.y) (reverse p.y) (reverseD i p.y)

def energyW (p : Raw) (i : ℕ) :=
  Wcalc (direct p.y) (reverse p.y) (fun j => direct (p.w j))
    (fun j => directD i (p.w j)) (fun j => reverse (p.w j)) (fun j => reverseD i (p.w j))

def Valid (p : Raw) (i : ℕ) : Prop :=
  (∀ r, smallList (p.y r)) ∧ (∀ j r, smallList (p.w j r)) ∧
  p.y 4 = [startY 4] ∧ (∀ j, p.w j 4 = [startW j 4]) ∧ checks i p.y ∧
  (∀ r, (listMag (p.w 0 r) 0 + listMag (p.w 1 r) 0) * 10^12 ≤
    ((Budget.row i).z : ℤ) * grid) ∧
  0 ≤ p.a ∧ 0 ≤ p.b ∧ costFits i p.a p.b ∧
  169 * p.energyY i ≤ p.a^2 ∧ 338 * p.energyW i ≤ p.b^2

instance (p : Raw) (i : ℕ) : Decidable (p.Valid i) := by
  unfold Valid costFits
  infer_instance

variable {y : Series}

theorem good_decode (h : ∀ i, smallList (y i)) : Good 136 (decodeAll y) :=
  Good.of_coeff (fun i => decode_degree (h i).1) (fun i j _ => decode_small (h i) j)

theorem checks_decode {i : ℕ} (h : ∀ r, smallList (y r)) (hg : checks i y) :
    Signed.checks i (decodeAll y) := by
  unfold Signed.checks Signed.signCheck Signed.rateCheck
  simp only [decodeAll,decode_hi (h 1).1,decode_hi (h 0).1,decode_lo (h 0).1,decode_lo (h 1).1,
    decode_floorp (h 0).1,decode_magp (h 0).1,decode_magp (h 2).1,decode_magp (h 3).1]
  exact hg

theorem pack_eq (y : Series) : pack (decodeAll y) = direct y :=
  funext fun i => (listPack_eq (y i)).symm

theorem packD_eq (i : ℕ) (y : Series) : pack (physical i (decodeAll y)) = directD i y :=
  funext fun r => (listPackDeriv_eq (speed i) (y r)).symm

theorem packRev_eq (h : ∀ i, smallList (y i)) :
    packRev (decodeAll y) = reverse y :=
  funext fun i => (listPackRev_eq (h i).1).symm

theorem packRevD_eq (i : ℕ) (h : ∀ i, smallList (y i)) :
    packRev (physical i (decodeAll y)) = reverseD i y :=
  funext fun r => (listPackRevDeriv_eq (speed i) (h r).1).symm

theorem valid_panel {p : Raw} {i : ℕ} (h : p.Valid i) : p.panel.Valid i := by
  obtain ⟨hy,hw,hf,hdir,hc,hz,ha,hb,he,h1,h2⟩ := h
  refine ⟨good_decode hy,fun j => good_decode (hw j),?_,?_,checks_decode hy hc,
    ?_,ha,hb,he,?_,?_⟩
  · change decode (p.y 4) = _
    simp [hf,decode]
  · intro j
    change decode (p.w j 4) = _
    simp [hdir,decode]
  · intro r
    change (magp 56 (decode (p.w 0 r)) 0 + magp 56 (decode (p.w 1 r)) 0) * 10^12 ≤ _
    rw [decode_magp (hw 0 r).1,decode_magp (hw 1 r).1]
    exact hz r
  · simp only [panel,Ysquare,pack_eq,packD_eq,packRev_eq hy,packRevD_eq i hy]
    exact h1
  · have hr (j) := packRev_eq (hw j)
    have hd (j) := packRevD_eq i (hw j)
    simp only [panel,Wsquare,pack_eq,packD_eq,packRev_eq hy,hr,hd]
    exact h2

end Raw

end LengthGrowth.RotatingFront.Short.Packed

#print axioms LengthGrowth.RotatingFront.Short.Packed.Raw.valid_panel
