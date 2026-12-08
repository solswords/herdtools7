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

func parts(x: integer) => (integer, integer, integer)
begin
    return (x, fail(), after());
end;

func main() => integer
begin
    var a, b, c: integer;
    (a, b, c) = parts(4);
    return a;
end;
