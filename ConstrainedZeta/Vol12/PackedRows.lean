import Lean
import ConstrainedZeta.Vol12.RootBench

set_option autoImplicit false

namespace PackedRows

open Lean Elab Term Command

private meta def parseInput (contents : String) : Except String (Array (Array Nat)) := do
  let lines := (contents.splitOn "\n").toArray
  unless lines.size ≥ 2 && lines.back! = "" do
    throw "packed input must be nonempty and end with one newline"
  let mut result := #[]
  for index in [:lines.size - 1] do
    let columns := (lines[index]!.splitOn " ").toArray
    unless columns.size = 16 do
      throw s!"row {index}: expected 16 decimal entries"
    let entries ← columns.mapM fun s => do
      let some n := s.toNat? | throw s!"row {index}: invalid decimal entry"
      unless toString n = s do
        throw s!"row {index}: expected canonical decimal entry"
      pure n
    result := result.push entries
  return result

private meta partial def build (rows : Array (Array Nat)) (start count : Nat) : Expr :=
  if count ≤ 1 then
    mkAppN (mkBVar 0) (rows[start]!.map mkRawNatLit)
  else
    let left := count / 2
    mkApp2 (mkConst ``Bool.and) (build rows start left) (build rows (start + left) (count - left))

/-- Elaborate a balanced conjunction of rows of raw natural-number literals. -/
elab "packed_rows " file:str : term => do
  let contents ← IO.FS.readFile file.getString
  let rows ← match parseInput contents with
    | .ok rows => pure rows
    | .error e => throwError e
  return .lam `test (mkConst ``RootBench.Check) (build rows 0 rows.size) .default

private meta partial def inspect (body : Expr) : Except String (Nat × String × Array String) := do
  let fields := body.getAppArgs
  if body.getAppFn.isConstOf ``Bool.and then
    unless fields.size = 2 do
      throw "expected exactly two arguments for Bool.and"
    let (left, leftShape, leftRows) ← inspect fields[0]!
    let (right, rightShape, rightRows) ← inspect fields[1]!
    let size := left + right
    unless left = size / 2 do
      throw "unbalanced or differently ordered conjunction"
    return (size, "B" ++ leftShape ++ rightShape, leftRows ++ rightRows)
  else
    unless body.getAppFn == mkBVar 0 && fields.size = 16 do
      throw "expected a sixteen-argument application of the bound checker"
    let entries ← fields.mapM fun expr => do
      match expr with
      | .lit (.natVal n) => pure (toString n)
      | _ => throw "expected a raw natural-number literal"
    return (1, "L", #[String.intercalate " " entries.toList])

/-- Read the already registered kernel declaration without reduction. Require one
    checker lambda and balanced Bool.and with only raw-natural checker leaves. -/
elab "#dump_packed_rows " value:ident " to " file:str : command => do
  let .defnInfo info ← getConstInfo value.getId | throwError "expected a definition"
  let .lam _ type body .default := info.value | throwError "expected exactly one checker lambda"
  unless type.isConstOf ``RootBench.Check do
    throwError "unexpected checker type in declaration"
  let (count, shape, rows) ← match inspect body with
    | .ok result => pure result
    | .error e => throwError e
  IO.FS.writeFile file.getString (String.intercalate "\n" (shape :: rows.toList) ++ "\n")
  logInfo m!"Packed export inspected {count} rows in {value.getId}"

end PackedRows
