var seed: integer = 3;
var derived: integer = seed + seed;

func main() => integer
begin
    let old = derived;
    seed = 9;
    assert derived == 6;
    return old + seed;
end;
