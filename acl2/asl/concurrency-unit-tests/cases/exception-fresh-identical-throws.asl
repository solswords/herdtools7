type Signal of exception {payload: integer};

func caught(x: integer) => integer
begin
    try
        throw Signal {payload = x};
    catch
        when e: Signal => return e.payload;
    end;
end;

func main() => integer
begin
    let first = caught(7);
    let second = caught(7);
    return first + second;
end;
