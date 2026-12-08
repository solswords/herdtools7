type Signal of exception {payload: integer};

func pair_or_throw(x: integer) => (integer, integer)
begin
    if x == 0 then
        throw Signal {payload = 17};
    end;
    return (x, x + 1);
end;

func main() => integer
begin
    var a, b: integer;
    try
        (a, b) = pair_or_throw(0);
    catch
        when Signal => (a, b) = pair_or_throw(5);
    end;
    return a - b;
end;
