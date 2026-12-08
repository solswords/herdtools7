type Signal of exception {payload: integer};

func fail() => integer
begin
    throw Signal {payload = 17};
end;

func after() => integer
begin
    let marker = 9;
    return marker;
end;

func take(a: integer, b: integer, c: integer) => integer
begin
    return a + b + c;
end;

func main() => integer
begin
    let before = 4;
    return take(before, fail(), after());
end;
