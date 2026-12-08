type Signal of exception {payload: integer};

func main() => integer
begin
    try
        throw Signal {payload = 7};
    catch
        when e: Signal => throw Signal {payload = e.payload + 1};
    end;
end;
