import Std

/-! Vol. 9, Di (4)–(6) and Huang (3). Row coordinates are ordered by
(power of t, component), with 16 components. A row is one natural number
in base 2^88, least significant lane first. See scripts/generate_rank.py for
untrusted elimination hints. No modular inverses supplied by it are trusted.
-/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
namespace ConstrainedZeta.Vol09.Rank

def p : Nat := 65521
def stride : Nat := 88
def block : Nat := 16 * stride
def units : Nat := ((1 <<< (44 * block)) - 1) / ((1 <<< block) - 1)
def lanes : Nat := ((1 <<< (44 * block)) - 1) / ((1 <<< stride) - 1)
def coeffMask : Nat := (1 <<< 16) - 1
def quotMask : Nat := lanes * ((1 <<< 26) - 1)
def recip : Nat := ((1 <<< 58) + p - 1) / p

/-- Each unreduced lane is below 2^41. Multiplication by ceil(2^58/p)
fits in 88 bits. Its rounding error is less than 1/p, so the high bits
are exactly the quotient. The mask separates quotients of adjacent lanes. -/
def red (x : Nat) : Nat :=
  x - p * (((x * recip) >>> 58) &&& quotMask)

theorem reciprocal_correct (x : Nat) (hx : x < 2^41) :
    x - p * ((x * recip) / 2^58) = x % p ∧ x * recip < 2^88 ∧
    (x * recip) / 2^58 < 2^26 := by
  have hr : recip = 4399053374517 := by decide +kernel
  rw [hr]
  unfold p
  omega

def basis (i : Nat) : Nat := 1 <<< (stride * i)
def pick (x i : Nat) : Nat := (x >>> (stride * i)) &&& (units * coeffMask)
/-- The masks and field constants fit into their allocated widths. -/
theorem lane_bounds : 80 * 65535 * 65535 + 65535 < (2:Nat)^41 ∧
    8 * 65535 * 65535 < (2:Nat)^41 ∧ 58 + 26 ≤ stride := by decide +kernel

def inv4 : Nat := (3 * p + 1) / 4
def slope : Nat := 3 * inv4 % p

theorem constants : 4 * inv4 % p = 1 ∧ 12017 * 12017 % p = 5 := by decide +kernel

/-- The two integer period matrices from cone.json, as (1,√5) pairs.
The common scale of a period basis drops out of the independence test. -/
abbrev Periods := List (List (Int × Int))

def period3 : Periods :=
  [[(0, 0), (160736889003264000, 0), (0, 0), (123416348134464000, 0), (0, 0), (0, 0)],
   [(442001269783019520, 0), (147707076896064000, 0), (3645150604797542400, 0), (184486415000832000, 0), (1902949923323904000, 0), (-49777768052490240, 0)],
   [(-722098991968284672, 0), (-721641948518736000, 0), (-5279099893808025600, 0), (-650041109424504000, 0), (-2651928659580928000, 0), (-21317124220729344, 0)],
   [(-188860832922746880, 0), (-50119620717600000, 0), (-1243627414693171200, 0), (15471770646150000, 0), (-827257308169420800, 0), (12437187031664640, 0)],
   [(153483457850376192, 0), (58057537765500000, 0), (1353123957964308480, 0), (-4095129895959375, 0), (777928984764088320, 0), (-2581868468035584, 0)]]

def period5 : Periods :=
  [[(0, 0), (5117658379822163750400, 1862490803753432563200), (0, 0), (3235969268014243924800, -954444637757776536000), (0, 0), (0, 0)],
   [(-5783783646164040437760, 30991108065083855861760), (19418833409576886936000, -1462323959491022712000), (202768943076796346127360, 156277263335510789821440), (28943881231150260018000, -3351848505460790958000), (229178426389109201571840, 8301239262737714442240), (-4584997483976795816448, -1073579944371591154176)],
   [(-205179220017861348349440, 45877186977968422863360), (-98048356879359867120000, 20352478157600057280000), (-1557365545780696872288000, 286780887903375312480000), (-82002957301980163653750, 16104508446961535501250), (-764982626056737672806400, 140247776318892751411200), (13269156034261352400000, -2834434316693571984000)],
   [(88146067033753344000000, -45710557746632755200000), (-12853438763114250000000, 4154253457016250000000), (42297204890324160000000, -52391200599815616000000), (-1905392770207171875000, 1206862356590296875000), (-218784443302172160000000, 84564769878457344000000), (-622063808680608000000, 988611132224620800000)],
   [(85692019097345310720000, -30536989843918602240000), (13431491442632812500000, -4750670953054687500000), (664505111615870361600000, -228255213652155187200000), (4744073145245888671875, -1473410799261474609375), (357315978769172070400000, -117784011511442636800000), (-3909068100000000000000, 1262539535040000000000)]]

def component (period : Periods) (i j : Nat) : Nat :=
  let pair := (period.getD i []).getD (5-j) (0,0)
  let a := ((pair.1 + 12017 * pair.2) % (65521 : Int)).toNat
  a * 4^j * (if j % 2 == 1 then 5 * inv4 else 1) % p

def endpoints (period : Periods) (j : Nat) : Nat :=
  (List.range 5).foldl (fun acc i =>
    let a := component period i j
    acc + (a + (((p - a) % p) <<< stride)) * basis (6+2*i)) 0

/-- D(t^k) = -k t^(k+1). There are at most 6+23 powers before shifting
by h. Apply the same scalar to the 16 entries of each degree. -/
def diffPowers (x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => diffPowers x k +
    ((x &&& (((1 <<< block) - 1) <<< (k*block))) * (p-k) <<< block)

def derive (a : Periods) (x : Nat) : Nat :=
  let ev := x &&& (units * coeffMask * (basis 0 + basis 2 + basis 4))
  let od := x &&& (units * coeffMask * (basis 1 + basis 3 + basis 5))
  let pos := units * coeffMask * (basis 6 + basis 8 + basis 10 + basis 12 + basis 14)
  let force := pick x 1 * endpoints a 1 + pick x 3 * endpoints a 3 + pick x 5 * endpoints a 5
  red (diffPowers x 30 + (ev <<< stride) + (od >>> stride) * (p-1) +
    ((od * (p-1) + force) <<< block) + (x &&& pos) * slope +
    (x &&& (pos <<< stride)) * (p-slope))

def startTerm (a : Periods) (j : Nat) : Nat :=
  let y := if j % 2 == 1 then basis (j-1) else endpoints a j <<< block
  Nat.repeat (fun z => red (z + derive a (derive a z))) ((j+1)/2) y

def initial (a : Periods) : Nat :=
  red ((List.range 6).foldl (fun s j => s + startTerm a j) 0)

def connection (a : Periods) (n : Nat) : List Nat :=
  let rec go : Nat → Nat → List Nat
    | 0, _ => []
    | j+1, x => x :: go j (derive a x)
  go (n+1) (initial a)

-- In each instruction, 9 bits give the backwards distance minus one,
-- followed by 16 bits of coefficient. Only already accepted rows can be used.
def axpy (past : List Nat) (code : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if code == 0 then 0 else
    past.getD (code % 512) 0 * ((code >>> 9) % 65536) +
    axpy past (code >>> 25) k

/-- Rows arrive in lexicographic (h,j) order. At h>0, shift the reduced
row (h-1,j) by one power of t. Its difference from t^h C_j is a combination
of earlier rows since the same shift preserves lexicographic order.
Then add a combination of earlier rows. Test a distinct leading position,
the exact nonzero leading value, and absence of entries above it. -/
def sweep (n : Nat) (raw past : List Nat) (seen prod : Nat) : List Nat → Nat
  | [] => prod
  | hint :: rest =>
    let base := if raw.isEmpty then past.getD n 0 <<< block else raw.headD 0
    let col := hint % 1024
    let y := red (base + axpy past (hint >>> 10) 80)
    let top := y >>> (stride * col)
    if hint >>> 2010 == 0 && base < (1 <<< (44 * block)) && col < 704 && (seen &&& (1 <<< col)) == 0 && 0 < top && top < p then
      sweep n raw.tail (y :: past) (seen ||| (1 <<< col)) (prod * top % p) rest
    else 0

/-- Kernel predicate for the concrete finite row certificates. Each success
accounts for exactly (n+1)(q+1) different invertible pivots. -/
def verify (a : Periods) (n q rank product : Nat) (hints : List Nat) : Bool :=
  hints.length == rank && rank == (n+1)*(q+1) && Nat.gcd product p == 1 &&
  n ≤ 23 && n+q+6 < 44 &&
  sweep n (connection a n) [] 0 1 hints == product
end ConstrainedZeta.Vol09.Rank
