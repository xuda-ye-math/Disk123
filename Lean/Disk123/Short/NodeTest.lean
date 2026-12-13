import Disk123.Short.NodeData
import Disk123.Short.NodeArithmetic

/-! Integer tests for the 12 positive nodes of each of the 27 ordered types. -/
noncomputable section
open Real Set Disk123.Table
namespace Disk123.Short.Nodes

def rho (i : Letter) := i.val+1
def side (i j : Letter) := 20*(rho i+rho j)
def column (k i j : Letter) := 3*rowIndex i j + k.val
def amount (k i j : Letter) (n : ℕ) := knot (column k i j) n

def read (k i j : Letter) (n p : ℕ) :=
  let t := (3*k.val+i.val)*3+j.val
  (samples >>> (28*(5*(12*t+(n-1))+p))) % 268435456

def row (p a b c d e f : ℕ) :=
  if p = 1 then a else if p = 2 then b else if p = 3 then c else
    if p = 4 then d else if p = 6 then e else f

def low (i j k : Letter) :=
  if i.val = 0 then row (pair j k) 1047197 1230959 1318116 1459455 1570796 1696124
  else if i.val = 1 then row (pair j k) 679673 841068 927295 1047197 1159279 1287002
  else row (pair j k) 505360 643501 722734 823033 927295 1047197

def weight (k i j : Letter) (a b c : ℕ) :=
  rho k ^ 2 * a + rho i ^ 2 * b + rho j ^ 2 * c

def test (k i j : Letter) (n : ℕ) :=
  let r := read k i j n
  let x := side i j + n
  let y := side k j
  let z := side k i
  certUpper (side i j) y z (r 0) && certLower x y z (r 1) &&
  certAngle y x z (r 2) && certAngle x y z (r 3) && certAngle x z y (r 4) &&
  decide (7*3141592*(r 1) + 12000000*weight k i j (low k i j) (low i k j) (low j k i) ≥
    7*3141593*(r 0) + 12000000*weight k i j (r 2) (r 3) (r 4) + 240000000*amount k i j n)

def all (k i j : Letter) :=
  let t := test k i j
  (amount k i j 0 == 0) && t 1 && t 2 && t 3 && t 4 && t 5 && t 6 &&
    t 7 && t 8 && t 9 && t 10 && t 11 && t 12

set_option maxHeartbeats 3000000 in
theorem all_ok (k i j : Letter) : all k i j = true := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> decide +kernel

theorem test_ok (k i j : Letter) {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 12) : test k i j n = true := by
  have h := all_ok k i j
  simp only [all,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩ := h
  interval_cases n
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12

theorem first (k i j : Letter) : amount k i j 0 = 0 := by
  have h := all_ok k i j
  simp only [all,Bool.and_eq_true,beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1

theorem low_eq (i j k : Letter) : (low i j k : ℝ) = microradians i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [low,microradians,row,pair,pairRow,R]

end Disk123.Short.Nodes
