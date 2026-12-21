import Lean

namespace GoBounds

-- A small, typed fragment of Go. The only variables are uint64 parameters.
inductive Arg where
  | offset | count | size
  deriving Lean.ToExpr

inductive Word where
  | arg (x : Arg)
  | add (x y : Arg)
  | sub (x y : Arg)
  deriving Lean.ToExpr

inductive Test where
  | le (x y : Word)
  | lt (x y : Word)
  | both (a b : Test)
  deriving Lean.ToExpr

def Arg.eval (o c s : UInt64) : Arg → UInt64
  | .offset => o
  | .count => c
  | .size => s

-- Like Go uint64, UInt64 addition and subtraction wrap modulo 2^64.
def Word.eval (o c s : UInt64) : Word → UInt64
  | .arg a => a.eval o c s
  | .add a b => a.eval o c s + b.eval o c s
  | .sub a b => a.eval o c s - b.eval o c s

def Test.eval (o c s : UInt64) : Test → Bool
  | .le a b => decide (a.eval o c s ≤ b.eval o c s)
  | .lt a b => decide (a.eval o c s < b.eval o c s)
  | .both a b => a.eval o c s && b.eval o c s

def Arg.render : Arg → String
  | .offset => "offset"
  | .count => "count"
  | .size => "size"

def Word.render : Word → String
  | .arg a => a.render
  | .add a b => a.render ++ "+" ++ b.render
  | .sub a b => a.render ++ "-" ++ b.render

def Test.render : Test → String
  | .le a b => a.render ++ " <= " ++ b.render
  | .lt a b => a.render ++ " < " ++ b.render
  | .both a b => a.render ++ " && " ++ b.render

def header := "package bounds\n\nfunc InBounds(offset, count, size uint64) bool {\n\treturn "
def footer := "\n}\n"
def Test.source (p : Test) := header ++ p.render ++ footer

def parseArg : String → Option Arg
  | "offset" => some .offset
  | "count" => some .count
  | "size" => some .size
  | _ => none

def parseWord (text : String) : Option Word := do
  if let [a, b] := text.splitOn "+" then return .add (← parseArg a) (← parseArg b)
  if let [a, b] := text.splitOn "-" then return .sub (← parseArg a) (← parseArg b)
  return .arg (← parseArg text)

def parseTest (text : String) : Option Test := do
  if let [a, b] := text.splitOn " <= " then return .le (← parseWord a) (← parseWord b)
  if let [a, b] := text.splitOn " < " then return .lt (← parseWord a) (← parseWord b)
  none

def parse (text : String) : Option Test := do
  let body := ((text.dropPrefix header).dropSuffix footer).toString
  match body.splitOn " && " with
  | [a, b] => return .both (← parseTest a) (← parseTest b)
  | [a] => parseTest a
  | _ => none

def source : String := include_str "../bounds/bounds.go"

def implementation : Test := by
  run_tac
    let some body := parse source | throwError "bounds.go is outside the supported Go fragment"
    Lean.Elab.Tactic.closeMainGoalUsing `parseGo (fun _ _ => pure (Lean.toExpr body))

-- The kernel checks the entire Go file against the very term we evaluate below.
theorem exact_source : implementation.source = source := by decide +kernel

end GoBounds
