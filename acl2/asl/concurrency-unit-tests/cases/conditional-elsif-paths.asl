func probe(x: integer) => boolean
begin
    let observed = x;
    return observed == 1;
end;

func choose(x: integer) => integer
begin
    if x == 0 then
        return 11;
    elsif probe(x) then
        return 22;
    else
        return 33;
    end;
end;

func main() => integer
begin
    let a = choose(0);
    let b = choose(1);
    let c = choose(2);
    return a + b + c;
end;
