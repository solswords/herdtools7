type Signal of exception {payload: integer};

func descend(n: integer) recurselimit 4
begin
    if n == 0 then
        throw Signal {payload = 7};
    end;
    descend(n - 1);
    assert FALSE;
end;

func main() => integer
begin
    var saved: integer = 0;
    try
        descend(2);
        return 99;
    catch
        when e: Signal => saved = e.payload;
    end;
    assert saved == 7;
    return saved;
end;
