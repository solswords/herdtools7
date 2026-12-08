func probe(x: integer) => boolean
begin
    let observed = x;
    return observed == 1;
end;

func main() => integer
begin
    let skip = 0;
    let take = 1;
    let skipped = (skip == 1) ==> probe(7);
    let rhs_false = (take == 1) ==> probe(0);
    let rhs_true = (take == 1) ==> probe(1);
    let a = if skipped then 100 else 0;
    let b = if rhs_false then 10 else 0;
    return if rhs_true then a + b + 1 else a + b;
end;
