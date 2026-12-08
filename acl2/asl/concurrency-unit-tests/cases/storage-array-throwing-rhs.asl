type Signal of exception {payload: integer};

func fail() => integer
begin
    throw Signal {payload = 7};
end;

readonly func index_of(x: integer) => integer
begin
    return x;
end;

func main() => integer
begin
    var a: array[[2]] of integer;
    a[[1]] = 3;
    let pos = 1;
    try
        a[[index_of(pos)]] = fail();
    catch
        when caught: Signal =>
            assert caught.payload == 7;
    end;
    assert a[[1]] == 3;
    return a[[0]];
end;
