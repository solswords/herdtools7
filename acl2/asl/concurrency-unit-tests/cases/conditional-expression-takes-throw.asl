type Signal of exception {payload: integer};

func fail() => integer
begin
    throw Signal {payload = 17};
end;

func choose(x: integer) => integer
begin
    let source = 8;
    return if x == 0 then fail() else source;
end;

func main() => integer
begin
    let result = choose(0);
    return result;
end;
